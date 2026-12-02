"""Eight states, free translations, paid gates changing at most four sources.

Run directly with Python 3. No project imports or third-party dependencies.
In the Walsh graph, bit 8*y+x records x -> y with x != y.
"""
from itertools import combinations, permutations, product

STATES = range(8)
GATES = {
    "A": (4, 5, 2, 3, 0, 1, 6, 7),
    "B": (6, 7, 2, 3, 2, 3, 6, 7),
    "C": (7, 6, 2, 3, 4, 5, 1, 0),
    "D": (6, 1, 2, 5, 2, 5, 6, 1),
}


def all_graphs():
    masks = [sum((bin(p & x).count("1") % 2) << x for x in STATES) for p in STATES]
    spectra = [sum(1 << x for x in STATES if bin(m ^ masks[x]).count("1") != 4)
               for m in range(256)]
    contribution = [[(s & ~(1 << y)) << (8 * y) for s in spectra] for y in STATES]
    identity = sum(m << (8 * y) for y, m in enumerate(masks))
    choices = [[d for d in STATES if d != s] for s in STATES]
    changes = [[sum(1 << (8 * y + s) for y, m in enumerate(masks)
                    if ((m >> s) ^ (m >> d)) & 1) for d in STATES] for s in STATES]
    graphs = set()
    rows = 0
    for width in range(1, 5):
        for src in combinations(STATES, width):
            for dest in product(*(choices[s] for s in src)):
                rows += 1
                pullbacks = identity
                for s, d in zip(src, dest):
                    pullbacks ^= changes[s][d]
                graph = 0
                for y in range(1, 8):
                    graph |= contribution[y][(pullbacks >> (8 * y)) & 255]
                graphs.add(graph)
    return rows, graphs


def height_seven(graphs):
    checked = survived = 0
    for order in permutations(range(1, 8)):
        layers = (0,) + order
        skip = sum(1 << (8 * y + x) for i, x in enumerate(layers) for y in layers[i + 2:])
        path = sum(1 << (8 * y + x) for x, y in zip(layers, layers[1:]))
        union = 0
        for g in graphs:
            if not (skip & g):
                union |= g
        survived += int((union & path) == path)
        checked += 1
    return checked, survived


def row(word):
    out = list(STATES)
    for c in word:
        out = [GATES[c][x] for x in out]
    return out


def pull(mask, transition):
    return sum(((mask >> y) & 1) << x for x, y in enumerate(transition))


def witness():
    target = sum(1 << x for x in (0, 2, 4, 6))
    translations = [tuple(x ^ t for x in STATES) for t in STATES]

    def closure(seed):
        return {pull(m, t) for m in seed for t in translations}

    seen = closure({target})
    sizes = []
    for cost in range(7):
        sizes.append(len(seen))
        if cost < 6:
            assert all(bin(m).count("1") == 4 for m in seen)
        else:
            assert {0, 255} <= seen
            break
        seen |= closure({pull(m, g) for m in seen for g in GATES.values()})
    assert sizes[:6] == [2, 4, 6, 8, 10, 12]
    for w in ("BCADAC", "BCADABCAB"):
        print(f"{w} -> {row(w)}")
    assert row("BCADAC") == [6, 2, 2, 6, 2, 6, 6, 2]
    assert pull(target, row("BCADAC")) == 255 and row("BCADABCAB") == [2] * 8
    print(f"cumulative reverse BFS sizes for costs 0..6: {sizes}; "
          "all earlier masks balanced, cost 6 reaches empty and full")


if __name__ == "__main__":
    total, graphs = all_graphs()
    print(f"enumerated nonidentity rows: {total}; distinct Walsh graphs: {len(graphs)}")
    checked, survived = height_seven(graphs)
    print(f"seven-layer permutations: {checked}; surviving permutations: {survived}")
    assert (total, len(graphs), checked, survived) == (188706, 5299, 5040, 0)
    witness()
