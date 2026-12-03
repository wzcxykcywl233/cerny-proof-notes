"""Construct and replay reset words from a complete transition table.

Input JSON: {"letters": {"f": [0, ...], "a": [...]}, "entry": "f"}.
Letters are arbitrary strings. Physical states are labelled 0,...,N-1.
Output words use lossless run-length encoding [[letter, repetitions], ...].
The certificate construction raises an error if its mathematical hypotheses
do not provide the required exact one-edge witness on a tested table.
"""
import argparse
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import json
import sys


def concat(*words):
    out = []
    for word in words:
        for letter, count in word:
            if out and out[-1][0] == letter:
                out[-1] = (letter, out[-1][1] + count)
            else:
                out.append((letter, count))
    return tuple(out)


def letters_word(raw):
    out = []
    for b in raw:
        if out and out[-1][0] == b:
            out[-1] = (b, out[-1][1] + 1)
        else:
            out.append((b, 1))
    return tuple(out)


def length(word):
    return sum(k for _, k in word)


def normalize(labels):
    seen = {}
    return tuple(seen.setdefault(x, len(seen)) for x in labels)


def partition_size(part):
    return max(part) + 1


def scc(n, edges):
    """Kosaraju, using an explicit stack in both passes."""
    out = [[] for _ in range(n)]
    rev = [[] for _ in range(n)]
    for x, y in edges:
        out[x].append(y)
        rev[y].append(x)
    seen = set()
    order = []
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, 0)]
        while stack:
            x, pos = stack[-1]
            if pos == len(out[x]):
                stack.pop()
                order.append(x)
                continue
            stack[-1] = (x, pos + 1)
            y = out[x][pos]
            if y not in seen:
                seen.add(y)
                stack.append((y, 0))
    labels = [-1] * n
    for root in reversed(order):
        if labels[root] != -1:
            continue
        labels[root] = root
        stack = [root]
        while stack:
            x = stack.pop()
            for y in rev[x]:
                if labels[y] == -1:
                    labels[y] = root
                    stack.append(y)
    return normalize(labels)


def apply_delta(delta, perm_or_row):
    out = [0] * len(delta)
    for i, value in enumerate(delta):
        if value:
            out[perm_or_row[i]] += value
    return tuple(out)


def row_delta(row):
    counts = [-1] * len(row)
    for j in row:
        counts[j] += 1
    return tuple(counts)


def unit(n, head, tail):
    out = [0] * n
    out[head] = 1
    out[tail] = -1
    return tuple(out)


class Table:
    def __init__(self, data):
        if not isinstance(data, dict) or not isinstance(data.get('letters'), dict):
            raise ValueError('expected letters object and entry letter')
        self.names = tuple(data['letters'])
        if not self.names or data.get('entry') not in self.names:
            raise ValueError('entry letter is missing')
        self.rows = tuple(tuple(data['letters'][b]) for b in self.names)
        self.N = len(self.rows[0])
        if self.N == 0 or any(len(row) != self.N for row in self.rows):
            raise ValueError('all letter rows must have the same positive size')
        if any(type(x) is not int or x < 0 or x >= self.N for row in self.rows for x in row):
            raise ValueError('transition outside the table')
        self.f = self.names.index(data['entry'])
        self.fword = ((self.f, 1),)
        self.frow = self.rows[self.f]
        self.S = tuple(sorted(set(self.frow)))
        self.r = len(self.S)
        self.index = {q: i for i, q in enumerate(self.S)}
        self.colour = tuple(self.index[q] for q in self.frow)
        self._powers = [[row] for row in self.rows]
        self._project = {}
        self.cheap = tuple(dict.fromkeys([self.fword] + [
            concat(((b, 1),), self.fword) for b in range(len(self.rows))]))
        self.cheap_rows = tuple(self.project(w) for w in self.cheap)
        if any(len(set(row)) != self.r for row in self.cheap_rows):
            raise ValueError('entry and one-letter returns must each permute the representatives')
        self.pair_cache = {}

    def project(self, word):
        cached = self._project.get(word)
        if cached is not None:
            return cached
        current = list(self.S)
        for b, count in word:
            powers = self._powers[b]
            while len(powers) < count.bit_length():
                p = powers[-1]
                powers.append(tuple(p[p[i]] for i in range(self.N)))
            power = 0
            while count:
                if count & 1:
                    p = powers[power]
                    current = [p[q] for q in current]
                count >>= 1
                power += 1
        try:
            out = tuple(self.index[q] for q in current)
        except KeyError:
            raise ValueError('a claimed return does not finish among the representatives')
        self._project[word] = out
        return out

    def encode(self, word):
        return [[self.names[b], count] for b, count in word]

    def distance(self):
        dist = [-1] * self.N
        queue = deque(self.S)
        for q in self.S:
            dist[q] = 0
        while queue:
            x = queue.popleft()
            for row in self.rows:
                y = row[x]
                if dist[y] < 0:
                    dist[y] = dist[x] + 1
                    queue.append(y)
        return dist

    def pair_bfs(self, starts, accept, cutoff, symmetric):
        """Shortest common raw middle word, retaining the chosen start key."""
        if symmetric:
            def pack(x, y):
                return x * self.N + y if x <= y else y * self.N + x
        else:
            def pack(x, y):
                return x * self.N + y
        parents = {}
        frontier = []
        for x, y, key in starts:
            k = pack(x, y)
            if k not in parents:
                parents[k] = (None, key)
                frontier.append(k)
        depth = 0
        while frontier and (cutoff is None or depth <= cutoff):
            nxt = []
            for k in frontier:
                x, y = divmod(k, self.N)
                if accept(self.colour[x], self.colour[y]):
                    reverse_word = []
                    while parents[k][0] is not None:
                        k, b = parents[k]
                        reverse_word.append(b)
                    return parents[k][1], letters_word(reversed(reverse_word))
                if depth == cutoff:
                    continue
                for b, row in enumerate(self.rows):
                    k2 = pack(row[x], row[y])
                    if k2 not in parents:
                        parents[k2] = (k, b)
                        nxt.append(k2)
            frontier = nxt
            depth += 1
        return None

    def break_word(self, part, split=False, cutoff=None):
        key = (part, split, cutoff)
        if key in self.pair_cache:
            return self.pair_cache[key]
        def starts():
            for i in range(self.r):
                for j in range(i):
                    if (part[i] == part[j]) == split:
                        yield self.S[i], self.S[j], 0
        answer = self.pair_bfs(starts(), lambda x, y: (part[x] != part[y]) == split,
                               cutoff, True)
        word = None if answer is None else concat(answer[1], self.fword)
        self.pair_cache[key] = word
        return word

    def check_full_word(self, word):
        states = set(range(self.N))
        for b, count in word:
            row = self.rows[b]
            for _ in range(count):
                states = {row[q] for q in states}
        if len(states) != 1:
            raise AssertionError('full forward replay did not reset the input table')
        return next(iter(states))


@dataclass(eq=False)
class Proof:
    # A nonnegative combination of actual full-S distribution differences.
    kind: str
    data: object
    delta: tuple
    weight: object       # sum of all nonnegative coefficients
    cost: int            # maximum length of one real member word


class Algebra:
    def __init__(self, table):
        self.tab = table
        self.empty = Proof('sum', (), (0,) * table.r, 0, 0)

    def atom(self, word):
        return Proof('word', word, row_delta(self.tab.project(word)), 1, length(word))

    def add(self, terms):
        clean = tuple((c, x) for c, x in terms if c and x.weight)
        if not clean:
            return self.empty
        if any(c < 0 for c, _ in clean):
            raise AssertionError('conic combination used a negative coefficient')
        if len(clean) == 1 and clean[0][0] == 1:
            return clean[0][1]
        delta = [0] * self.tab.r
        for c, x in clean:
            for i, value in enumerate(x.delta):
                if value:
                    delta[i] += c * value
        return Proof('sum', clean, tuple(delta), sum(c * x.weight for c, x in clean),
                     max(x.cost for _, x in clean))

    def shift(self, proof, word):
        if not word or not proof.weight:
            return proof
        row = self.tab.project(word)
        drift = row_delta(row)
        delta = tuple(x + proof.weight * d for x, d in zip(apply_delta(proof.delta, row), drift))
        return Proof('shift', (proof, word), delta, proof.weight, proof.cost + length(word))

    def choose(self, proof, target):
        """Descend the positive DAG, never expanding it into an explicit list."""
        tail = ()
        def gain(node, suffix):
            if suffix:
                row = self.tab.project(suffix)
                base = sum(y in target for y in row) - len(target)
                return sum(v for i, v in enumerate(node.delta) if row[i] in target) + node.weight * base
            return sum(node.delta[i] for i in target)
        if gain(proof, tail) <= 0:
            raise AssertionError('selected cone edge does not enter the target')
        while proof.kind != 'word':
            if proof.kind == 'shift':
                proof, shiftword = proof.data
                tail = concat(shiftword, tail)
            else:
                proof = next((x for c, x in proof.data if c > 0 and gain(x, tail) > 0), None)
                if proof is None:
                    raise AssertionError('positive conic gain had no positive member')
        word = concat(proof.data, tail)
        if sum(y in target for y in self.tab.project(word)) <= len(target):
            raise AssertionError('real word did not have the claimed gain')
        return word


@dataclass
class Edge:
    tail: int
    head: int
    proof: Proof


def assert_root(edge):
    if edge.proof.delta != unit(len(edge.proof.delta), edge.head, edge.tail):
        raise AssertionError('stored signed edge was not an exact unit root')


class PaidGraph:
    def __init__(self, algebra, edges=()):
        self.alg = algebra
        self.n = algebra.tab.r
        self.adj = [[] for _ in range(self.n)]
        for edge in edges:
            assert_root(edge)
            self.adj[edge.tail].append(edge)
        self._paths = {}

    def path(self, source, target):
        if source not in self._paths:
            parents = {source: None}
            q = deque([source])
            while q:
                x = q.popleft()
                for edge in self.adj[x]:
                    if edge.head not in parents:
                        parents[edge.head] = edge
                        q.append(edge.head)
            self._paths[source] = parents
        parents = self._paths[source]
        if target not in parents:
            raise AssertionError('paid block lacks a directed internal path')
        edges = []
        while target != source:
            edge = parents[target]
            edges.append(edge)
            target = edge.tail
        return edges[::-1]

    def decompose(self, delta, part):
        """Positive internal transport along directed paths of the paid graph."""
        residual = list(delta)
        terms = []
        for u in range(self.n):
            if residual[u] >= 0:
                continue
            for v in range(self.n):
                if residual[v] <= 0 or part[v] != part[u]:
                    continue
                amount = min(-residual[u], residual[v])
                terms.extend((amount, edge.proof) for edge in self.path(u, v))
                residual[u] += amount
                residual[v] -= amount
                if residual[u] == 0:
                    break
        if any(residual):
            raise AssertionError('correction vector had nonzero block total')
        proof = self.alg.add(terms)
        if proof.delta != tuple(delta):
            raise AssertionError('incorrect internal transport')
        return proof

    def edges(self):
        return [edge for row in self.adj for edge in row]


def selected_forest(algebra, edges, part):
    full = PaidGraph(algebra, edges)
    keys = {}
    for i, group in enumerate(part):
        center = part.index(group)
        if i == center:
            continue
        for edge in full.path(center, i) + full.path(i, center):
            keys.setdefault((edge.tail, edge.head), edge)
    return PaidGraph(algebra, keys.values())


class Constructor:
    def __init__(self, table):
        self.tab = table
        self.alg = Algebra(table)
        self.old = PaidGraph(self.alg)
        self.part = tuple(range(table.r))
        self.layers = []
        self.shifts = {}
        self.sizes = {}
        self.single_prev = {}
        todo = deque()
        for x in table.S:
            self.single_prev[x] = (-1, -1, 0)
            todo.append(x)
        while todo:
            x = todo.popleft()
            depth = self.single_prev[x][2]
            self.sizes[depth] = self.sizes.get(depth, 0) + 1
            for b, row in enumerate(table.rows):
                y = row[x]
                if y not in self.single_prev:
                    self.single_prev[y] = (x, b, depth + 1)
                    todo.append(y)
        # The physical representative of a colour need not be the label qf.
        self.rep_for_colour = {table.colour[x]: x for x in table.S}
        self.original_bad = {}
        for x in self.single_prev:
            rep = self.rep_for_colour[table.colour[x]]
            defects = []
            for b, row in enumerate(table.rows):
                i = table.colour[row[rep]]
                j = table.colour[row[x]]
                if i != j:
                    defects.append((b, i, j))
            if defects:
                self.original_bad[x] = defects
        if table.r == 1:
            self.d = 0
        else:
            shortest = table.break_word(self.part)
            if shortest is None:
                raise ValueError('the representative set cannot be compressed')
            self.d = length(shortest) - 1

    def shifted_edge(self, edge, word):
        row = self.tab.project(word)
        result = Edge(row[edge.tail], row[edge.head], self.alg.shift(edge.proof, word))
        assert_root(result)
        return result

    def physical_shortest(self, x):
        letters = []
        while self.single_prev[x][0] != -1:
            previous, b, _ = self.single_prev[x]
            letters.append(b)
            x = previous
        return letters_word(reversed(letters))

    def unpaid(self):
        out = []
        for x, defects in self.original_bad.items():
            for b, i, j in defects:
                if self.part[i] != self.part[j]:
                    out.append((self.single_prev[x][2], x, b))
                    break
        return sorted(out)

    def h_orbits(self):
        labels = self.part
        edges = set()
        for row in self.tab.cheap_rows:
            edges.update((labels[i], labels[j]) for i, j in enumerate(row))
        return scc(partition_size(labels), edges)

    def h_closure(self, seeds, limit, make_proofs):
        part = self.part
        found = {}
        frontier = []
        for seed in seeds:
            pair = (part[seed.tail], part[seed.head])
            if pair not in found:
                found[pair] = seed
                frontier.append((seed.tail, seed.head, seed))
        steps = 0
        while frontier and (limit is None or steps < limit):
            nxt = []
            for x, y, seed in frontier:
                for row, word in zip(self.tab.cheap_rows, self.tab.cheap):
                    a, b = row[x], row[y]
                    pair = (part[a], part[b])
                    if pair in found:
                        continue
                    new_seed = self.shifted_edge(seed, word) if make_proofs else None
                    found[pair] = new_seed
                    nxt.append((a, b, new_seed))
            frontier = nxt
            steps += 1
        return found

    def exact_root(self, word):
        part = self.part
        row = self.tab.project(word)
        atom = self.alg.atom(word)
        d = [0] * partition_size(part)
        for i, value in enumerate(atom.delta):
            d[part[i]] += value
        plus = [i for i, x in enumerate(d) if x > 0]
        minus = [i for i, x in enumerate(d) if x < 0]
        split = next(((i, j) for i in range(self.tab.r) for j in range(i)
                      if part[i] == part[j] and part[row[i]] != part[row[j]]), None)
        if len(plus) == len(minus) == 1:
            a, b = part.index(minus[0]), part.index(plus[0])
            desired = unit(self.tab.r, b, a)
            scaled = self.alg.add([(Fraction(1, d[plus[0]]), atom)])
            correction = self.old.decompose([z - v for z, v in zip(desired, scaled.delta)], part)
            proof = self.alg.add([(1, scaled), (1, correction)])
            tag = 'drift-and-split' if split is not None else 'drift'
        elif not plus and split is not None:
            x, y = split
            a, b = row[x], row[y]
            prior = self.old.decompose(unit(self.tab.r, y, x), part)
            pushed = self.alg.shift(prior, word)
            desired = unit(self.tab.r, b, a)
            correction = self.old.decompose([z - v for z, v in zip(desired, pushed.delta)], part)
            proof = self.alg.add([(1, pushed), (1, correction)])
            tag = 'balanced-split'
        else:
            raise ValueError('first broken block row has no exact one-edge drift or balanced split')
        edge = Edge(a, b, proof)
        assert_root(edge)
        return edge, tag

    def build_layer(self, use_coarse):
        part = self.part
        size = partition_size(part)
        if size == 1:
            return
        orbits = self.h_orbits()
        unpaid = self.unpaid()
        if not unpaid:
            raise ValueError('nontrivial permutation quotient remains; table cannot use this route')
        first_depth, first_state, first_letter = unpaid[0]
        is_late = (first_depth > self.d - 2 and partition_size(orbits) == 1 and
                   (2 * first_depth > self.tab.N - self.tab.r or
                    any(0 < t < first_depth and n == 1 for t, n in self.sizes.items())))
        # A caller may request the coarse window even when the late-point
        # shortcut applies. The explicit short words are still checked.
        if is_late and not use_coarse:
            word = concat(self.physical_shortest(first_state), ((first_letter, 1),), self.tab.fword)
            route = 'late-point'
        else:
            word = self.tab.break_word(part)
            if word is None:
                raise ValueError('no word breaks the current block permutation')
            route = 'coarse-window'
        root, tag = self.exact_root(word)
        seeds = [root]
        bootstrap = 0
        gates = 0
        while True:
            closed = self.h_closure(seeds, None, False)
            relation = scc(size, closed)
            if partition_size(relation) == size:
                types = {(orbits[i], orbits[j]) for i, j in closed}
                short = self.h_closure(seeds, self.tab.r - 1, True)
                values = list(short.values())
                starts = [(self.tab.S[x.tail], self.tab.S[x.head], i) for i, x in enumerate(values)]
                result = self.tab.pair_bfs(starts, lambda a, b: (orbits[part[a]], orbits[part[b]]) not in types,
                                           self.d - 1, False)
                if result is None:
                    raise ValueError('cheap real permutations could not force another orbit type')
                i, middle = result
                seeds.append(self.shifted_edge(values[i], concat(middle, self.tab.fword)))
                bootstrap += 1
                continue
            short = self.h_closure(seeds, 2 * self.tab.r - 2, True)
            internal = [edge for (i, j), edge in short.items() if relation[i] == relation[j]]
            sub = scc(size, ((part[edge.tail], part[edge.head]) for edge in internal))
            if normalize(sub) != normalize(relation):
                raise AssertionError('short edges failed to recover the full cheap SCC relation')
            lifted = normalize(relation[x] for x in part)
            gate = None
            if route != 'late-point' and partition_size(lifted) > 1:
                gate = self.tab.break_word(lifted, split=True, cutoff=self.d - 1)
            if gate is not None:
                # Internal paths, followed by this genuine permutation,
                # transmit the whole SCC relation to its image.
                seeds.extend(self.shifted_edge(edge, gate) for edge in internal)
                gates += 1
                if gates > self.tab.r:
                    raise AssertionError('stabilization did not consume any active classes')
                continue
            self.old = selected_forest(self.alg, self.old.edges() + internal, lifted)
            self.part = lifted
            self.layers.append(dict(input_blocks=size, output_blocks=partition_size(lifted),
                                    method=route, witness_kind=tag, witness=self.tab.encode(word),
                                    witness_length=length(word), orbit_start_gates=bootstrap,
                                    stabilizing_gates=gates,
                                    paid_edge_max=max(e.proof.cost for e in self.old.edges())))
            return

    def crossing_edge(self, target):
        return next(e for e in self.old.edges() if e.tail not in target and e.head in target)

    def run(self, use_coarse=False):
        while partition_size(self.part) > 1:
            self.build_layer(use_coarse)
        target = {0}
        segments = []
        gain_sizes = []
        while len(target) < self.tab.r:
            edge = self.crossing_edge(target)
            word = self.alg.choose(edge.proof, target)
            before = len(target)
            row = self.tab.project(word)
            target = {i for i, y in enumerate(row) if y in target}
            if len(target) <= before:
                raise AssertionError('an actual segment failed to extend its target')
            segments.append(word)
            gain_sizes.append((before, len(target)))
        word = concat(self.tab.fword, *reversed(segments))
        sink = self.tab.check_full_word(word)
        return dict(states=self.tab.N, rank=self.tab.r, first_middle=self.d,
                    slack=self.tab.N - self.tab.r + 1 - self.d,
                    layers=self.layers, backward_growth=gain_sizes,
                    forward_segments=[self.tab.encode(w) for w in reversed(segments)],
                    word=self.tab.encode(word), word_length=length(word), final_state=sink)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON transition table')
    parser.add_argument('--coarse', action='store_true',
                        help='also use the coarse window if a single late point would suffice')
    args = parser.parse_args()
    with open(args.input, encoding='utf-8') as handle:
        data = json.load(handle)
    print(json.dumps(Constructor(Table(data)).run(args.coarse), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
