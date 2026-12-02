"""Check all cutoffs on two complete subset spaces and all 8-point gate menus."""
from collections import Counter
from itertools import combinations, product

A = (1, 0, 2, 3, 1, 0, 6, 7)
B = (3, 6, 5, 0, 4, 5, 6, 7)


def weight(x):
    return bin(x).count("1")


def sign(p, x):
    return (-1) ** (weight(p & x) % 2)


def coefficients(mask):
    return tuple(sum(sign(p, x) for x in range(8) if mask >> x & 1) for p in range(8))


FOURIER = tuple(coefficients(mask) for mask in range(256))
VISIBLE = ((4, 6, 7), (2, 4, 5, 6, 7), (1, 2, 4, 5, 6, 7), tuple(range(1, 8)))


def neutral(q, stages):
    return [sum(size ** q for size in group.values()) for group in stages]


def groups():
    result = []
    for j, visible in enumerate(VISIBLE, 1):
        group = Counter()
        for coeffs in FOURIER:
            if all(coeffs[p] == 0 for p in visible):
                group[(coeffs[0], coeffs[2] if j == 1 else 0)] += 1
        result.append(group)
    return result


def preimage_table(row):
    single = [0] * len(row)
    for x, y in enumerate(row):
        single[y] |= 1 << x
    table = [0]
    for bitset in single:
        table += [item | bitset for item in table]
    return table


def audit_all_subsets(q):
    m = 8 * q
    perms = [tuple(i ^ shift for i in range(m)) for shift in (1, 2, 4)]
    perms.append(tuple((i + 8) % m for i in range(m)))
    cheap = [preimage_table(p) for p in perms]
    gates = [preimage_table(row + tuple(range(8, m))) for row in (A, B)]
    if q > 1:
        gates.append(preimage_table([i + 8 if i < 8 and i & 2 == 0 else i
                                     for i in range(m)]))

    # Partition subsets into zero-cost translation orbits.
    orbit_of = [-1] * (1 << m)
    orbits = []
    for mask in range(1 << m):
        if orbit_of[mask] >= 0:
            continue
        orbit_of[mask] = len(orbits)
        members = [mask]
        for current in members:
            for p in cheap:
                nxt = p[current]
                if orbit_of[nxt] < 0:
                    orbit_of[nxt] = len(orbits)
                    members.append(nxt)
        orbits.append(members)

    # A detector is a subset orbit on which one gate can change cardinality.
    # Until that change all intervening transitions preserve cardinality.
    reverse = [set() for orbit in orbits]
    dist = [0] * len(orbits)
    queue = []
    for i, members in enumerate(orbits):
        size = weight(members[0])
        for u in members:
            for gate in gates:
                v = gate[u]
                if weight(v) != size:
                    if dist[i] == 0:
                        dist[i] = 1
                        queue.append(i)
                else:
                    reverse[orbit_of[v]].add(i)
    for i in queue:
        for j in reverse[i]:
            if not dist[j]:
                dist[j] = dist[i] + 1
                queue.append(j)

    counts = Counter()
    for mask in range(1 << m):
        by_formula = 0
        layers = [FOURIER[(mask >> (8 * j)) & 255] for j in range(q)]
        for j, visible in enumerate(VISIBLE, 1):
            if (len({v[0] for v in layers}) != 1 or
                    any(v[p] for v in layers for p in visible) or
                    (j == 1 and len({v[2] for v in layers}) != 1)):
                by_formula = j
                break
        assert by_formula == dist[orbit_of[mask]]
        counts[by_formula] += 1
    observed = [sum(counts[j] for j in range(k + 1, 5)) + counts[0] for k in range(1, 5)]
    assert observed == neutral(q, groups())
    print("q, minimum nonzero gate counts 1..4:", q, [counts[i] for i in range(1, 5)])


def walsh_gate_graphs():
    # Each byte y represents the possible predecessor frequencies of y.
    parities = [[int(sign(p, x) == -1) for x in range(8)] for p in range(8)]
    masks = [sum(parities[p][x] << x for x in range(8)) for p in range(8)]
    spectral = []
    for mask in range(256):
        spectral.append(sum(1 << a for a in range(8)
                            if sum(sign(a, i) * (-1 if mask >> i & 1 else 1)
                                   for i in range(8)) != 0))
    choices = [[y for y in range(8) if x != y] for x in range(8)]
    graphs = set()
    nrows = 0
    for width in range(1, 5):
        for src in combinations(range(8), width):
            for dest in product(*(choices[x] for x in src)):
                if set(src) == set(dest):
                    continue
                nrows += 1
                graph = 0
                for p in range(1, 8):
                    pullback = masks[p]
                    for x, y in zip(src, dest):
                        if parities[p][x] != parities[p][y]:
                            pullback ^= 1 << x
                    graph |= (spectral[pullback] & ~(1 << p)) << (8 * p)
                graphs.add(graph)
    assert (nrows, len(graphs)) == (187936, 5173)
    return graphs


def audit_all_menus():
    graphs = walsh_gate_graphs()
    checked = 0
    for others in product(range(1, 6), repeat=6):
        # All reachable frequencies have some distance. Truncate at five;
        # the target can be named 1 by a linear change of coordinates.
        if not {1, 2, 3, 4} <= set(others):
            continue
        labels = (0, 5, *others)
        forbidden = sum(1 << (8 * y + x) for x in range(8) for y in range(8)
                        if labels[y] > labels[x] + 1)
        combined = 0
        for g in graphs:
            if not (g & forbidden):
                combined |= g
        seen = 1
        while True:
            nxt = seen
            for y in range(1, 8):
                if ((combined >> (8 * y)) & seen):
                    nxt |= 1 << y
            if nxt == seen:
                break
            seen = nxt
        assert seen != 255
        checked += 1
    assert checked == 3360
    print("8-point support<=4, gate types, excluded height assignments:", len(graphs), checked)


if __name__ == "__main__":
    for q in (1, 2):
        audit_all_subsets(q)
    audit_all_menus()
