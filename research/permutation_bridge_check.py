"""Exact bridges to raw-letter fibre layers, including the five-state cycle type."""
from collections import Counter, deque
from itertools import product
from math import gcd
from pathlib import Path
from random import Random
import sys

if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
    sys.path.insert(0, str(Path(sys.argv[1])))
from four_state_layers_check import actions, best_layers, bits, compose, dist, menu
from binary_slow_gate_check import full_menu, table


def reverse_cost(edges):
    n = (len(edges) - 1).bit_length()
    back = [[] for _ in edges]
    for s in range(1, len(edges)):
        for t in edges[s]:
            back[t].append(s)
    cost = {1 << i: 0 for i in range(n)}
    queue = deque(cost)
    while queue:
        t = queue.popleft()
        for s in back[t]:
            if s not in cost:
                cost[s] = 1 + cost[t]
                queue.append(s)
    return cost


def inspect(rows, rotation):
    n = len(rows[0])
    full = (1 << n) - 1
    states = {i: [a[i] for a in rows] for i in range(n)}
    if any(len(dist(states, [i])) < n for i in range(n)):
        return
    edges = list(zip(*(actions(a) for a in rows)))
    exact = reverse_cost(edges)
    if full not in exact:
        return
    entrance = dist(edges, [full])
    kept = menu(rows)
    cuts, fibres = {}, {}
    for w, f in kept:
        cuts.setdefault(actions(f)[full], w)
        for y in set(f):
            block = sum(1 << i for i, z in enumerate(f) if z == y)
            if 1 < len(bits(block)) < n:
                fibres.setdefault(block, w)
    layers = best_layers(rows, edges, fibres)
    # Minimum arbitrary bridge to any finite layer, allowing intermediate true drops.
    any_steps = {s: 0 for s in layers}
    back = [[] for _ in edges]
    for s in range(1, full + 1):
        for t in edges[s]:
            back[t].append(s)
    queue = deque(any_steps)
    while queue:
        t = queue.popleft()
        for s in back[t]:
            if s not in any_steps:
                any_steps[s] = 1 + any_steps[t]
                queue.append(s)
    # Keep only shortest suffix trajectories to distinguish exact total price.
    tight_steps = {}
    for s in sorted(exact, key=exact.get):
        if s in layers and len(layers[s]) == exact[s]:
            tight_steps[s] = 0
        else:
            choices = [1 + tight_steps[t] for t in edges[s]
                       if exact[t] == exact[s] - 1 and t in tight_steps]
            if choices:
                tight_steps[s] = min(choices)
    record = {}
    for rank in range(2, n):
        all_cuts = [s for s in entrance if len(bits(s)) == rank]
        valid = [s for s in cuts if len(bits(s)) == rank]
        free = min((len(entrance[s]) + exact[s] for s in all_cuts), default=None)
        listed = min((len(cuts[s]) + exact[s] for s in valid), default=None)
        options = []
        for t in range(n - 1):  # permutation type (n-1,1) in this census
            choices = []
            for s in valid:
                u = compose(s, 'ab'[rotation] * t, edges)
                if u in layers:
                    choices.append(len(cuts[s]) + t + len(layers[u]))
            options.append(min(choices, default=None))
        first_any = min((any_steps[s] for s in valid if s in any_steps), default=None)
        first_tight = min((tight_steps[s] for s in valid if s in tight_steps and
                           len(cuts[s]) + exact[s] == listed), default=None)
        record[rank] = free, listed, first_any, first_tight, options
    return exact[full], record


def five():
    rows = ((3, 4, 2, 1, 3), (4, 0, 1, 3, 2))
    for order, rotated in [(rows, 1), (rows[::-1], 0)]:
        threshold, out = inspect(order, rotated)
        assert threshold == 14 and out == {
            2: (14, None, None, None, [None] * 4),
            3: (14, 14, 2, 2, [None, None, 14, 14]),
            4: (14, 14, 4, 4, [None] * 4)}
    print("Five-state witness, both orders:", out)
    hard = ((2,3,4,4,0),(1,2,3,0,4))
    threshold, extra = inspect(hard, 1)
    assert threshold == 13 and extra[4] == (13,13,3,5,[None]*4)
    edges = list(zip(*(actions(f) for f in hard)))
    word = 'aababaa'
    S = compose(31, 'a', edges)
    T = compose(S, 'ababa', edges)
    assert bits(S) == [0,2,3,4] and bits(T) == [0,2,3] and bits(compose(T,word,edges)) == [4]
    assert word in {w for w, f in menu(hard)}
    print("Five-step witness:", extra[4], "a/ababa/aababaa")


def sweep():
    # Ordinary states 0..3 form the cycle; state 4 is fixed.
    b = (1, 2, 3, 0, 4)
    powers = [tuple(range(5))]
    for _ in range(3):
        powers.append(tuple(b[x] for x in powers[-1]))
    rep = set()
    stats = {k: Counter() for k in (2, 3, 4)}
    # Order, pure bridge t to achieve the listed optimum, arbitrary bridge to it.
    total = 0
    money = Counter()
    for a in product(range(5), repeat=5):
        if a in rep or len(set(a)) in (1, 5):
            continue
        orbit = {tuple(p[a[powers[(-j) % 4][x]]] for x in range(5))
                 for j, p in enumerate(powers)}
        rep.update(orbit)
        for rows, rot in [((a, b), 1), ((b, a), 0)]:
            result = inspect(rows, rot)
            if result is None:
                continue
            total += len(orbit)
            for k, (free, listed, earliest, tight, curve) in result[1].items():
                if free is None:
                    key = ('no rank',)
                elif listed is None:
                    key = ('no listed rank',)
                else:
                    if free != listed:
                        money[k, "list gap"] += len(orbit)
                    if all(c is None for c in curve):
                        money[k, "no pure entry"] += len(orbit)
                    power = next((i for i, c in enumerate(curve) if c == listed), None)
                    key = ('listed', power, tight)
                stats[k][key] += len(orbit)
    print("Five-state fixed permutation, both alphabet orders; weighted tables:", total)
    for k, values in stats.items():
        print(k, sorted(values.items(), key=lambda x: repr(x[0])))
        assert sum(values.values()) == total
    assert total == 2656
    assert stats[3] == {("listed",0,0):2516,("listed",1,1):8,("listed",2,2):16,
                        ("listed",None,1):4,("no rank",):112}
    assert stats[4] == {("listed",0,0):1024, ("no rank",):1248,
                        **{("listed",None,k):v for k,v in enumerate((164,160,28,24,8),1)}}
    print("List loss vs unrestricted; pure powers with no finite entry:", money)
    assert money == {(4, "no pure entry"):332, (2, "list gap"):76}
    return total, stats


def slow_gate_sample(ell):
    m = 2 * ell
    rows = table(ell)
    P, gate = rows
    # The invariant core E of gate and the two orbits of P prove the safe-domain bound.
    E = set(range(m + 1))
    assert {gate[x] for x in E} == E and {P[x] for x in range(m)} == set(range(m))
    states = set(range(3 * ell))
    F = [0] * (ell - 1) + [1]
    for a in [1] + F * (ell + 1):
        states = {rows[a][x] for x in states}
    assert len(states) == ell
    # Every full-rank section after the gate returns to D plus a single upper point.
    for phase in range(ell):
        src = set(range(m)) | {m + phase}
        assert len({gate[x] for x in src}) == m + 1 - (phase == ell - 1)


def slow_gate_full(ell):
    rows = table(ell)
    n = len(rows[0])
    m = 2 * ell
    full = (1 << n) - 1
    words = full_menu(rows)
    edges = list(zip(*(actions(row) for row in rows)))
    fibres, cuts = {}, {}
    for f, w in words:
        image = f[1:n+1]
        masks = {}
        for x, y in enumerate(image):
            masks[y] = masks.get(y, 0) | (1 << x)
        if len(masks) == m + 1:
            s = sum(1 << (y-1) for y in masks)
            cuts.setdefault(s, len(w))
        for seed in masks.values():
            if 1 < len(bits(seed)) < n:
                fibres.setdefault(seed, len(w))
    inf = 10**6
    layer = [inf] * (full+1)
    for seed, w in fibres.items():
        layer[seed] = min(layer[seed], w)
        if edges[seed][1] & ~seed == 0:
            outer = seed | sum(1 << i for i, y in enumerate(rows[1]) if seed & (1 << y))
            layer[outer] = min(layer[outer], w + 1)
    # Propagate a concrete layer word to every initial subset on which it works.
    for i in range(n):
        for s in range(1, full+1):
            if s & (1 << i) == 0:
                layer[s] = min(layer[s], layer[s | (1 << i)])
    exact = reverse_cost(edges)
    earliest = [s for s in exact if layer[s] < inf and len(bits(s)) >= 2]
    rev = [[] for s in edges]
    for s in range(1, full+1):
        for t in edges[s]:
            rev[t].append(s)
    hops = dict.fromkeys(earliest, 0)
    queue = deque(hops)
    while queue:
        t = queue.popleft()
        for s in rev[t]:
            if s not in hops:
                hops[s] = 1 + hops[t]
                queue.append(s)
    tight = dict.fromkeys([s for s in earliest if layer[s] == exact[s]], 0)
    for s in sorted(exact, key=exact.get):
        if s not in tight:
            next_steps = [tight[t] for t in edges[s] if t in tight and exact[t]+1 == exact[s]]
            if next_steps:
                tight[s] = 1 + min(next_steps)
    opt = min(l + exact[s] for s, l in cuts.items())
    answer = (len(words), max(len(bits(seed & ((1<<m)-1))) for seed in fibres),
              min(hops[s] for s in cuts), min(tight[s] for s, l in cuts.items()
                                              if l+exact[s] == opt and s in tight), opt)
    assert all(layer[compose(s, 'a'*j, edges)] == inf for s in cuts for j in range(ell))
    print("slow gate: menu size, max lower fibre, first entry, first optimal entry, total", ell, answer)
    expected = {3:(1239,2,15,15,29), 5:(9635,2,47,50,70)}
    assert answer == expected[ell]
    return answer


def spectral_check():
    rng = Random(332)
    periods = [5, 7, 8]
    combined = 280
    total = good = 0
    for _ in range(200):
        bad = [{i for i in range(d) if rng.randrange(4) == 0} for d in periods]
        bound = 1
        for component in bad:
            bound *= 1 + len(component)
        hits = [t for t in range(combined) if all(t % d not in js for d, js in zip(periods, bad))]
        if hits:
            assert hits[0] < min(combined, bound)
            good += 1
        total += 1
    print("modular phase intersection certificates", good, "/", total)


def fixed_pair(cycles):
    starts, ends, n = [], [], sum(cycles)
    b = list(range(n))
    v = list(range(n))
    k = 0
    for length in cycles:
        starts.append(k + 1)
        ends.append(k)
        for j in range(length):
            b[k + j] = k + ((j + 1) % length)
            v[k + j] = k + 1
        k += length
    c = list(range(n))
    for x, y in zip(starts, starts[1:] + starts[:1]):
        c[x] = y
    u = tuple(ends[0] if x in ends else x for x in range(n))
    rows = [tuple(b), tuple(v), u, tuple(c)]
    K, S = set(ends), set(starts)
    assert {i for i, y in enumerate(u) if y == ends[0]} == K
    assert {x for x in v} == S
    assert [j for j, row in enumerate(rows) if {row[1], row[2]} == {1}] == [1]
    assert [j for j, row in enumerate(rows) if {row[ends[0]], row[ends[1]]} == {ends[0]}] == [2]
    assert all(set(i for i, y in enumerate(row) if y in K) == K for row in (u, c))
    period = 1
    for length in cycles:
        period = period * length // gcd(period, length)
    for t in range(period):
        assert (S == K) == (t == period - 1)
        S = {b[x] for x in S}
    # A short independent reset: kill one cycle label after another via conjugated folds.
    # The word below is constructed on the canonical representatives after applying v.
    active = set(v)
    for _ in range(len(cycles) - 1):
        # Choose a nonzero marker label to fold into cycle zero, keeping those
        # already in cycle zero in that cycle; v restores all marker positions.
        target_cycle = next(j for j, x in enumerate(starts) if j and x in active)
        for _ in range(cycles[target_cycle] - 1):
            active = {b[x] for x in active}
        active = {v[u[x]] for x in active}
    assert active == {starts[0]}
    print("fixed bridge cycles", cycles, "first successful exponent", period-1)


if __name__ == '__main__':
    five()
    spectral_check()
    for sizes in ([3, 5, 7], [7, 8, 9], [11, 12]):
        fixed_pair(sizes)
    for ell in (3, 5, 13, 211):
        slow_gate_sample(ell)
    if '--census' in sys.argv:
        sweep()
        for ell in (3, 5):
            slow_gate_full(ell)
