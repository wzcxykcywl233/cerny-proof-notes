"""Construct a reset word using the shrinking return cutoff (single raw entry letter).

A shortest path in the quotient can switch representatives inside a paid block.
Only real edge words occur in the proof DAG and in the reset word it returns.
"""
import argparse
from collections import deque
from heapq import heappop, heappush
import json

from paid_route import (Constructor, Edge, Table, concat, length,
                        normalize, partition_size, scc, selected_forest)


def components(n, edges):
    return normalize(scc(n, ((edge.tail, edge.head) for edge in edges)))


def groups(part):
    return [tuple(i for i, k in enumerate(part) if k == j) for j in range(partition_size(part))]


class BlockPaths:
    def __init__(self, table, part, cutoff, h):
        self.table = table
        self.part = part
        self.blocks = groups(part)
        self.edges = []
        for block in self.blocks:
            starts = [table.S[i] for i in block]
            parents = {x: None for x in starts}
            todo = deque((x, 0) for x in starts)
            hits = {}
            while todo:
                x, depth = todo.popleft()
                label = part[table.colour[x]]
                hits.setdefault(label, (x, depth))
                if depth == cutoff:
                    continue
                for b, row in enumerate(table.rows):
                    y = row[x]
                    if y not in parents:
                        parents[y] = (x,b)
                        todo.append((y,depth+1))
            arcs = {}
            for dest, (x, depth) in hits.items():
                middle = []
                while parents[x] is not None:
                    x, b = parents[x]
                    middle.append(((b,1),))
                word = concat(*reversed(middle), table.fword)
                assert length(word) == depth + 1
                arcs[dest] = word
            self.edges.append(arcs)
        self.cap = 2*(len(self.blocks)-1) + (table.N - table.r)//h
        self.saved = {}

    def from_block(self, start):
        if start in self.saved:
            return self.saved[start]
        paths = {start: ()}
        costs = {start: 0}
        queue = [(0,start)]
        while queue:
            cost, p = heappop(queue)
            if cost != costs[p]:
                continue
            for q, word in self.edges[p].items():
                price = cost+length(word)
                if q not in costs or price < costs[q]:
                    costs[q] = price
                    paths[q] = paths[p]+((q,word),)
                    heappush(queue,(price,q))
        if len(costs) != len(self.blocks):
            raise ValueError("the priced return menu and paid blocks do not connect this quotient")
        assert max(costs.values()) <= self.cap, (costs,self.cap)
        self.saved[start] = paths
        return paths


class UniformConstructor(Constructor):
    def __init__(self, table):
        super().__init__(table)
        self.h = 1
        self.history = []
        self.selected = []

    def crossing_edge(self, target):
        for level, forest in enumerate(self.history, 1):
            for edge in forest.edges():
                if edge.tail not in target and edge.head in target:
                    self.selected.append(level)
                    return edge
        raise AssertionError("no recorded layer cuts a proper target")

    def run(self, use_coarse=True):
        report = super().run(use_coarse)
        report["backward_selected_levels"] = self.selected
        return report

    def tree(self, edges, members):
        mask = set(members)
        part = normalize(0 if i in mask else i+1 for i in range(self.tab.r))
        return selected_forest(self.alg,edges,part).edges()

    def large_component(self, paths, cutoff):
        blocks = groups(self.part)
        equal = len({len(b) for b in blocks}) == 1
        limit = self.d-1 if equal else cutoff
        word = self.tab.break_word(self.part, split=True, cutoff=limit)
        edges = list(self.old.edges())
        if word is not None:
            edges.extend(self.shifted_edge(edge,word) for edge in self.old.edges())
            kind = 'short-permutation-split'
        else:
            if not equal:
                raise ValueError("unequal paid blocks had no splitting permutation below the cutoff")
            word = self.tab.break_word(self.part)
            if word is None:
                raise ValueError("the core has a preserved nontrivial permutation quotient")
            root, kind = self.exact_root(word)
            for path in paths.from_block(self.part[root.tail]).values():
                suffix = concat(*(w for _,w in path))
                edges.append(self.shifted_edge(root,suffix))
        part = components(self.tab.r,edges)
        large = max(groups(part),key=len)
        assert len(large) >= 2*self.h
        return large,self.tree(edges,large),kind,word

    def spread(self, paths, large, tree):
        original = self.old.edges()
        all_edges = list(original)
        start_block = self.part[large[0]]
        for path in paths.from_block(start_block).values():
            current_tree = tree
            for dest, word in path:
                shifted = [self.shifted_edge(edge,word) for edge in current_tree]
                edges = original + shifted
                current = components(self.tab.r,edges)
                point = paths.blocks[dest][0]
                members = [i for i, c in enumerate(current) if c == current[point]]
                assert len(members) >= len(large)
                current_tree = self.tree(edges,members)
            all_edges.extend(current_tree)
        part = components(self.tab.r,all_edges)
        assert min(map(len,groups(part))) >= 2*self.h
        return part,selected_forest(self.alg,all_edges,part)

    def cover_returns(self, protected, forest, cutoff):
        # Detect a missing image by a shortest pair word. Every new pair of
        # edges is derived from the fixed protected forest at its fixed cost.
        edges = forest.edges()
        part = protected
        starts = [(self.tab.S[x],self.tab.S[y],(x,y))
                  for block in groups(protected) for x in block for y in block if x < y]
        while partition_size(part)>1:
            found = self.tab.pair_bfs(starts,lambda x,y:part[x]!=part[y],cutoff,True)
            if found is None:
                break
            (x,y),middle = found
            word = concat(middle,self.tab.fword)
            for u,v in ((x,y),(y,x)):
                proof = self.alg.add([(1,e.proof) for e in forest.path(u,v)])
                edges.append(self.shifted_edge(Edge(u,v,proof),word))
            newer = components(self.tab.r,edges)
            assert partition_size(newer) < partition_size(part)
            part = newer
        # Cheap closure adds at most one short control per strict coarsening.
        while partition_size(part)>1:
            current = selected_forest(self.alg,edges,part).edges()
            more = [self.shifted_edge(e,w) for e in current for w in self.tab.cheap]
            newer = components(self.tab.r,edges+more)
            if newer == part:
                break
            edges += more
            part = newer
        return part,selected_forest(self.alg,edges,part)

    def build_layer(self,use_coarse=True):
        e = self.tab.N-self.tab.r
        cutoff = min(self.d-1,e//self.h+1)
        paths = BlockPaths(self.tab,self.part,cutoff,self.h)
        large,tree,tag,word = self.large_component(paths,cutoff)
        protected,forest = self.spread(paths,large,tree)
        prior = self.part
        self.part,self.old = self.cover_returns(protected,forest,cutoff)
        self.layers.append(dict(input_blocks=partition_size(prior),
                                output_blocks=partition_size(self.part),
                                minimum_bound=self.h, middle_cutoff=cutoff,
                                membership_sizes=[len(b) for b in groups(self.part)],
                                witness_kind=tag,witness=self.tab.encode(word),
                                paid_edge_max=max(edge.proof.cost for edge in self.old.edges())))
        self.history.append(self.old)
        self.h *= 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    args = parser.parse_args()
    with open(args.input,encoding="utf8") as f:
        data = json.load(f)
    print(json.dumps(UniformConstructor(Table(data)).run(),ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
