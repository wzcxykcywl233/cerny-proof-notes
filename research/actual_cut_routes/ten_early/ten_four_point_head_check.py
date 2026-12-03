"""Ten physical states, rank-six letter, real four-point image by time five."""
from functools import reduce
from itertools import permutations, product
from operator import and_

POINTS = tuple(range(4))
PERMS = tuple(permutations(POINTS))
ROWS = tuple(product(POINTS, repeat=4))


def images(row):
    return tuple(sum(1 << x for x in {row[i] for i in range(len(row))
                                      if mask >> i & 1})
                 for mask in range(1 << len(row)))


ACT = {row: images(row) for row in ROWS}
# One side of each nontrivial two-colouring, with point 3 on the other side.
CUTS = {p: sum(1 << (s - 1) for s in range(1, 8) if ACT[p][s] == s)
        for p in PERMS}
IDENTITY = POINTS


def canonical(family):
    orbit = []
    for s in PERMS:
        inverse = tuple(s.index(i) for i in POINTS)
        orbit.append(tuple(sorted(tuple(s[p[inverse[i]]] for i in POINTS)
                                  for p in family)))
    return min(orbit)


def complete_families(family=(), cuts=127, start=1):
    if not cuts:
        if any(reduce(and_, (CUTS[p] for p in family if p != g), 127) == 0
               for g in family):
            return
        if family == canonical(family):
            yield family
        return
    for i in range(start, len(PERMS)):
        p = PERMS[i]
        new = cuts & CUTS[p]
        if new != cuts:
            yield from complete_families(family + (p,), new, i+1)


def price_full(menu, diameter):
    dist = [1000]*16
    dist[15] = 5
    todo = [15]
    for s in todo:
        for row, fee in menu:
            z = ACT[row][s]
            if dist[z] > dist[s]+fee:
                dist[z] = dist[s]+fee
                todo.append(z)
    possible = [dist[s] for s in (1, 2, 4, 8)]
    possible += [d+diameter for s,d in enumerate(dist) if bin(s).count('1')==2]
    possible += [2*d+8+diameter for s,d in enumerate(dist) if bin(s).count('1')==3]
    return min(possible)


def four_point(full, cheap, max_orbits, diameter):
    stats = [0, 0]
    exceptional = set()

    def add_light(menu, cuts):
        price = price_full(menu, diameter)
        stats[0] += 1
        if price <= 81:
            return
        if bin(cuts).count('1') <= (1 << (max_orbits - 1))-1:
            stats[1] += 1
            exceptional.add(tuple(sorted(set(menu))))
            return
        for p in PERMS[1:]:
            new = cuts & CUTS[p]
            if new != cuts:
                add_light(menu + [(p, cheap)], new)

    for group in complete_families():
        for h in ROWS:
            if h not in CUTS:
                add_light([(g, full) for g in group]+[(h,12)], 127)
    return stats, exceptional


first, ex1 = four_point(7, 6, 3, 42)
second, ex2 = four_point(8, 6, 2, 40)
print("first", first, "second", second, "exceptional", len(ex2), flush=True)
assert len(tuple(complete_families())) == 9
assert not ex1
singular_rows = {(3,2,0,2), (3,2,3,1)}
# The second run chooses a full family containing the cheaper row as well.
fixed = [((0,1,3,2),8), ((2,3,0,1),8), ((2,3,0,1),6)]
expected = {tuple(sorted(fixed+[(h,12)])) for h in singular_rows}
assert ex2 == expected, ex2


def six_price(menu):
    dist = [1000]*64
    dist[63] = 1
    todo = [63]
    for mask in todo:
        for act, cost, domain in menu:
            if mask & ~domain:
                continue
            z = act[mask]
            if dist[z] > dist[mask]+cost:
                dist[z] = dist[mask]+cost
                todo.append(z)
    answer = 1000
    for s,d in enumerate(dist):
        k = bin(s).count('1')
        if 1 <= k <= 4:
            answer = min(answer, (d,d+40,2*d+48,4*d+62)[k-1])
    return answer


counts = [0, 0, 0]
def real_lifts(C, menu, pending):
    v = six_price(menu)
    if v <= 81:
        counts[2] = max(counts[2], v)
        return
    assert pending, (C, v)
    row, fee, domain = pending[0]
    sources = [[i for i,x in enumerate(C) if x == right] for right in row]
    if domain == 63:  # The width-four logical row has unrestricted values outside E.
        sources += [range(6), range(6)]
    for q in product(*sources):
        counts[1] += 1
        real_lifts(C, menu+[(images(q), fee, domain)], pending[1:])


for C in product(POINTS, repeat=6):
    if len(set(C)) != 4:
        continue
    counts[0] += 1
    for h in singular_rows:
        pending = [((2,3,0,1),2,63), ((0,1,3,2),4,15), (h,8,15)]
        menu = [(images(C),4,63)]
        menu += [(ACT[row],fee+4,15) for row,fee,_ in pending]
        real_lifts(C, menu, pending)
print("surjections, candidate lifts, worst final bill", counts, flush=True)
assert counts == [1560,4720,77]
