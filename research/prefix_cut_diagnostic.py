"""Section-29 prefix menu and exact versus constructive suffixes, over F_101.

Place beside entry_inverse_test.py and portal_span_check.py, or pass their directory.
Each printed minimum includes the complete prefix. Letters are read left to right.
"""
from collections import deque
from functools import lru_cache
from heapq import heappop, heappush
import sys

if len(sys.argv) > 1:
    sys.path.insert(0, sys.argv[1])
from entry_inverse_test import Basis, image, monomials, raw_prefix_list, size
from portal_span_check import table as double_table, span_left


def distances(rows):
    n = len(rows[0])
    full = (1 << n) - 1
    adj = [[0] * (full + 1) for row in rows]
    rev = [[] for mask in range(full + 1)]
    for row, out in zip(rows, adj):
        for s in range(1, full + 1):
            bit = s & -s
            out[s] = out[s ^ bit] | (1 << row[bit.bit_length() - 1])
            rev[out[s]].append(s)
    remaining = {1 << i: 0 for i in range(n)}
    queue = deque(remaining)
    while queue:
        t = queue.popleft()
        for s in rev[t]:
            if s not in remaining:
                remaining[s] = remaining[t] + 1
                queue.append(s)
    assert len(remaining) == full
    return adj, remaining


def best_prefixes(initial, adj):
    """Exact shortest full words extending one of the supplied labeled seeds."""
    best = {}
    heap = []
    for s, w in initial:
        if s not in best or (len(w), w) < (len(best[s]), best[s]):
            best[s] = w
            heappush(heap, (len(w), w, s))
    while heap:
        length, w, s = heappop(heap)
        if best[s] != w:
            continue
        for a, out in enumerate(adj):
            t = out[s]
            if t not in best or length + 1 < len(best[t]):
                best[t] = w + (a,)
                heappush(heap, (length + 1, best[t], t))
    return best


def partial_menu(rows, limit):
    """The original pivot order, stopped after all decisions through length limit."""
    n = len(rows[0])
    terms = monomials(n, 2)
    d = len(terms)
    assert limit <= d - 1
    pos = {s: i for i, s in enumerate(terms)}
    action = [[pos[image(s, row)] for s in terms] for row in rows]

    def vector(g):
        out = [0] * (d * d)
        for i, y in enumerate(g):
            out[i * d + y] = 1
        return out

    identity = tuple(range(d))
    basis = Basis()
    basis.add(vector(identity))
    entries = [(identity, ())]
    for g, w in entries:
        if len(w) == limit:
            continue
        for a, f in enumerate(action):
            h = tuple(f[i] for i in g)
            if basis.add(vector(h)):
                entries.append((h, w + (a,)))
    return entries


def menus(rows, adj, limit):
    n = len(rows[0])
    full = (1 << n) - 1
    entries = raw_prefix_list(rows)[1] if limit is None else partial_menu(rows, limit)
    menu = {(): full}
    for _, w in entries[1:]:
        menu[w] = adj[w[-1]][menu[w[:-1]]]
    inside = {}
    sure = []
    possible = []
    for w, s in menu.items():
        if s not in inside or len(w) < len(inside[s]):
            inside[s] = w
        for a, out in enumerate(adj):
            u = w + (a,)
            if u in menu:
                continue
            escaped = (out[s], u)
            possible.append(escaped)
            if limit is None or len(u) <= limit:
                sure.append(escaped)
    outside_lower = best_prefixes(possible, adj)
    outside_upper = best_prefixes(sure, adj) if limit is not None else outside_lower
    return len(menu), inside, outside_lower, outside_upper


def replay(s, w, adj):
    for a in w:
        s = adj[a][s]
    return s


def exact_suffix(s, adj, rem):
    w = []
    while rem[s]:
        a = next(a for a, out in enumerate(adj) if rem[out[s]] == rem[s] - 1)
        w.append(a)
        s = adj[a][s]
    return tuple(w)


def span_suffix(s, adj, m):
    # Fixed geometry from portal_span_check. First put every survivor on the lower wheel.
    w = (1, 0, 1, 1)
    s = replay(s, w, adj)
    assert s < 1 << m
    while size(s) > 1:
        points = [i for i in range(m) if (s >> i) & 1]
        old_width, left = span_left(points, m)
        block = (0,) * (m - 1 - left) + (1,) + (0,) * m + (1,)
        s = replay(s, block, adj)
        assert s < 1 << m
        assert span_left([i for i in range(m) if (s >> i) & 1], m)[0] < old_width
        w += block
    return w


def trim_one(s, geom, adj, rem):
    best = geom(s)
    bits = s
    while bits:
        bit = bits & -bits
        bits ^= bit
        w = geom(s ^ bit)
        t = replay(s, w, adj)
        assert size(t) <= 2
        w += exact_suffix(t, adj, rem)
        if len(w) < len(best):
            best = w
    return best


def minimum(options, k, price):
    return min(((len(w) + price(s), len(w), w, s) for s, w in options.items()
                if size(s) == k), default=None)


def first_drops(start, adj):
    """One shortest real first-drop segment for every distinct possible terminal image."""
    rank = size(start)
    paths = {start: ()}
    ends = {}
    queue = deque([start])
    while queue:
        s = queue.popleft()
        for a, out in enumerate(adj):
            t = out[s]
            w = paths[s] + (a,)
            if size(t) < rank:
                ends.setdefault(t, w)
            elif t not in paths:
                paths[t] = w
                queue.append(t)
    return ends


def show(entry):
    if entry is None:
        return None
    total, length, w, s = entry
    return total, length, ''.join('ab'[a] for a in w), hex(s)


def diagnose(rows, label, target_ranks, limit=None, wheel=None):
    n = len(rows[0])
    full = (1 << n) - 1
    adj, rem = distances(rows)
    num, inside, outside_lo, outside_hi = menus(rows, adj, limit)
    allwords = best_prefixes([(full, ())], adj)
    prices = [('exact', rem.__getitem__)]
    if wheel:
        geom = lru_cache(None)(lambda s: span_suffix(s, adj, wheel))
        repaired = lru_cache(None)(lambda s: trim_one(s, geom, adj, rem))
        for name, certificate in [('span', geom), ('span+optional one-point repair', repaired)]:
            def price(s, witness=certificate):
                w = witness(s)
                assert size(replay(s, w, adj)) == 1
                return len(w)
            prices.append((name, price))
    print(label, 'basis words inspected', num, 'depth limit', limit,
          'empty-prefix threshold', rem[full])
    totals = []
    for k in target_ranks:
        assert 1 < k < n
        for name, price in prices:
            free = minimum(allwords, k, price)
            good = minimum(inside, k, price)
            # A partial list suffices to prove an INSIDE optimum if it meets
            # a lower bound computed over all reachable rank-k states/all words.
            if limit is not None:
                assert good and free and good[0] == free[0]
            lo = minimum(outside_lo, k, price)
            hi = minimum(outside_hi, k, price)
            print('rank', k, name, 'in', show(good), 'free', show(free),
                  'outside interval', (lo[0], hi[0]), 'certified outside word', show(hi))
            for sc in (good, free, hi):
                if sc:
                    assert replay(full, sc[2], adj) == sc[3]
            totals.append((None if good is None else good[0], free[0], lo[0], hi[0]))
    return totals


def check_cerny_cut():
    for n in range(3, 11):
        adj, rem = distances([list(range(1, n)) + [0], list(range(n - 1)) + [0]])
        full = (1 << n) - 1
        prefixes = best_prefixes([(full, ())], adj)
        assert rem[full] == (n - 1) ** 2
        for s, w in prefixes.items():
            length = len(w)
            lower = (n - 1) ** 2 + max(0, n - 1 - (length - 1) // n - size(s))
            assert length + rem[s] >= lower
    for h in range(3, 9):
        for k in range(2, 13):
            n = h * k
            rows = [list(range(1, n)) + [0], list(range(n - 1)) + [0]]
            state = (1 << n) - 1
            turns, length = 0, 0

            def read(a):
                nonlocal state, turns, length
                state = image(state, rows[a])
                turns += a == 0
                length += 1

            def push():
                if ((n - 1 - turns) % n) % h != h - 2:
                    read(1)

            read(1)
            for block in range(1, n - 1):
                if block <= h - 1:
                    push()
                for _ in range(n - 1):
                    read(0)
                    if block <= h - 1:
                        push()
                if block == h - 1:
                    assert size(state) == k and length <= 2 * h * n
                read(1)
            assert size(state) == 1 and length <= (n - 1) ** 2 + (h - 1) * (n - k)
    print("Cerny early-cut bound: subset distances n=3..10 and 66 explicit words checked")


def main():
    check_cerny_cut()
    cycle = [1, 2, 3, 4, 5, 0]
    fold = [1, 0, 4, 3, 0, 5]
    assert diagnose([cycle, fold], 'six-state two-letter table', [2]) == [(11, 10, 10, 10)]
    adj, rem = distances([cycle, fold])
    s = replay(63, (1, 0, 1, 0), adj)
    assert s == 0x27
    ends = first_drops(s, adj)
    wait = min(map(len, ends.values()))
    fastest = [(w, t) for t, w in ends.items() if len(w) == wait]
    assert len(ends) == 6 and fastest == [((1, 1), 0x23)]
    assert wait + rem[0x23] == 10
    assert ends[0x19] == (0, 0, 1) and len(ends[0x19]) + rem[0x19] == rem[s] == 9
    print('six-state first drop from baba:', len(ends), 'end images, fastest bb gives 2+8;',
          'aab gives 3+6')
    cases = diagnose(double_table(8, [0, 0, 0, 0, 1, 1]), 'double wheel m=8',
                     [8, 9], limit=11, wheel=8)
    assert cases == [(63, 63, 64, 64), (108, 108, 109, 109), (105, 105, 106, 106),
                     (63, 63, 65, 65), (117, 117, 119, 119), (114, 114, 116, 116)]


if __name__ == '__main__':
    main()
