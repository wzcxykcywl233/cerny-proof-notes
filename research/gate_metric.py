"""Check the weighted rank formula by Dijkstra on the literal subset automaton."""
from heapq import heappush, heappop
from itertools import combinations
from math import inf
from random import Random


def set_bits(mask, size):
    return [i for i in range(size) if mask & (1 << i)]


def subset_distances(size, letters, target_rank):
    """One reverse multi-source Dijkstra per rank covers every initial subset."""
    reverse = [[] for _ in range(1 << size)]
    for source in range(1, 1 << size):
        for a, b, do_swap, price in letters:
            bits_a = source & (1 << a)
            bits_b = source & (1 << b)
            target = source
            if do_swap and bool(bits_a) != bool(bits_b):
                target ^= (1 << a) | (1 << b)
            if not do_swap and bits_a:
                target = (source ^ (1 << a)) | (1 << b)
            if target != source:
                reverse[target].append((source, price))
    initial = [mask for mask in range(1, 1 << size)
               if bin(mask).count("1") == target_rank]
    return distances(reverse, [(start, 0) for start in initial])


def distances(graph, sources):
    known = [inf] * len(graph)
    heap = []
    for vertex, cost in sources:
        if cost < known[vertex]:
            known[vertex] = cost
            heappush(heap, (cost, vertex))
    while heap:
        cost, vertex = heappop(heap)
        if cost != known[vertex]:
            continue
        for neighbor, step in graph[vertex]:
            candidate = cost + step
            if candidate < known[neighbor]:
                known[neighbor] = candidate
                heappush(heap, (candidate, neighbor))
    return known


def graph_of(size, edges):
    graph = [[] for _ in range(size)]
    for a, b, price in edges:
        graph[a].append((b, price))
        graph[b].append((a, price))
    return graph


def check_table(size, edges, anchor, gates, check_fibres=False):
    graph = graph_of(size, edges)
    weights = distances(graph, gates)
    to_anchor = distances(graph, [(anchor, 0)])
    letters = [(a, b, True, price) for a, b, price in edges]
    letters.extend((a, anchor, False, price) for a, price in gates)
    checked = 0
    for rank in range(1, size + 1):
        exact = subset_distances(size, letters, rank)
        if check_fibres and rank == 1:
            for fibre in range(2, size + 1):
                assert min(exact[mask] for mask in range(1, 1 << size)
                           if bin(mask).count("1") == fibre) == fibre * (fibre - 1) // 2
        for mask in range(1, 1 << size):
            active = set_bits(mask, size)
            losses = len(active) - rank
            if losses < 0:
                continue
            if anchor in active:
                costs = sorted(weights[x] for x in active if x != anchor)
                assert sum(costs[:losses]) == exact[mask]
            price = 0
            if losses:
                price = min(min(weights[z], to_anchor[z])
                            + sum(sorted(weights[x] for x in active if x != z)[:losses])
                            for z in active)
            assert price == exact[mask], (
                size, edges, anchor, gates, mask, rank, exact[mask])
            checked += 1
    return checked


def main():
    counts = [0, 0]
    for size in (2, 3, 4):
        pairs = list(combinations(range(size), 2))
        for edge_mask in range(1, 1 << len(pairs)):
            edges = [(a, b, 1 + (j + edge_mask) % 5)
                     for j, (a, b) in enumerate(pairs) if edge_mask & (1 << j)]
            if inf in distances(graph_of(size, edges), [(0, 0)]):
                continue
            for anchor in range(size):
                others = [x for x in range(size) if x != anchor]
                for gate_mask in range(1, 1 << len(others)):
                    gates = [(x, 1 + (x + gate_mask) % 7)
                             for j, x in enumerate(others) if gate_mask & (1 << j)]
                    counts[0] += 1
                    counts[1] += check_table(size, edges, anchor, gates)
    print("All connected graph topologies up to 4, all targets and nonempty gate sets:",
          counts[0], "weighted tables,", counts[1], "(initial image, target rank) checks")
    random = Random(82175)
    checks = 0
    for sample in range(90):
        size = 5 + sample % 3
        pairs = {(random.randrange(b), b) for b in range(1, size)}
        pairs.update((a, b) for a, b in combinations(range(size), 2)
                     if random.random() < 0.2)
        edges = [(a, b, random.randint(1, 12)) for a, b in sorted(pairs)]
        anchor = random.randrange(size)
        candidates = [x for x in range(size) if x != anchor]
        gates = [(x, random.randint(1, 12))
                 for x in random.sample(candidates, random.randint(1, len(candidates)))]
        checks += check_table(size, edges, anchor, gates)
    print("90 additional weighted tables on 5 to 7 states:", checks, "checks")
    for size in range(2, 11):
        edges = [(a, a + 1, 1) for a in range(size - 1)]
        check_table(size, edges, 0, [(1, 1)], check_fibres=True)
    print("V_r: every subset and target rank, minimum fibre costs for 2 <= r <= 10")


if __name__ == "__main__":
    main()

