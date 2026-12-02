"""Optimize the two-wheel geometric certificate over all macro orders and one optional exception."""
from functools import lru_cache
from heapq import heappop, heappush, heapify
from itertools import product

from prefix_cut_diagnostic import (best_prefixes, distances, double_table, exact_suffix, menus,
                                   minimum, replay, show, size)


def lower_macro_policy(m, adj, rem):
    n = 2 * m - 1
    rev = {}
    value = {}
    step = {}
    actions = [(0,), (1,) + (0,) * m + (1,)]
    for core in range(1, 1 << m):
        for e in range(n):
            key = core, e
            for w in actions:
                target = replay(core, w, adj), replay(1 << e, w, adj).bit_length() - 1
                assert target[0] < 1 << m
                rev.setdefault(target, []).append((key, w))
            if size(core) == 1:
                value[key] = rem[core | (1 << e)]
    todo = [(d, key) for key, d in value.items()]
    heapify(todo)
    while todo:
        d, t = heappop(todo)
        if value[t] != d:
            continue
        for s, w in rev.get(t, ()):
            if s not in value or d + len(w) < value[s]:
                value[s] = d + len(w)
                step[s] = w, t
                heappush(todo, (value[s], s))
    assert len(value) == ((1 << m) - 1) * n
    return value, step


def main():
    m = 8
    n = 2 * m - 1
    full = (1 << n) - 1
    rows = double_table(m, [0, 0, 0, 0, 1, 1])
    adj, rem = distances(rows)
    values, steps = lower_macro_policy(m, adj, rem)
    unrestricted = best_prefixes([(full, ())], adj)
    _, inside, outside_lo, outside_hi = menus(rows, adj, 11)
    leaders = [w for j in range(5) for w in product((0, 1), repeat=j)]
    infinity = float('inf')

    @lru_cache(None)
    def certificate(s, exception, lead):
        if size(s) == 1:
            return 0
        opt = (infinity, None)
        for e in range(n):
            if not (s >> e) & 1:
                continue
            core = s ^ (1 << e) if exception else s
            for w in leaders if lead else [()]:
                t = replay(core, w, adj)
                if t >= 1 << m:
                    continue
                extra = replay(1 << e, w, adj).bit_length() - 1
                val = len(w) + values[t, extra]
                if val < opt[0]:
                    opt = val, (w, (t, extra))
            if not exception:
                break
        if opt[0] == infinity:
            return infinity
        w, key = opt[1]
        while key in steps:
            v, key = steps[key]
            w += v
        c, e = key
        w += exact_suffix(c | (1 << e), adj, rem)
        assert len(w) == opt[0] and size(replay(s, w, adj)) == 1
        return len(w)

    checked = []
    for k in [8, 9]:
        for exc in [False, True]:
            price = lambda s: certificate(s, exc, True)
            scores = [minimum(pool, k, price) for pool in
                      (inside, outside_lo, outside_hi, unrestricted)]
            print('rank', k, 'exception', exc, 'in/out-lo/out-hi/free', *map(show, scores))
            ns = [sc[0] for sc in scores]
            assert ns[0] == ns[3] and ns[1] == ns[2]
            checked.append((ns[0], ns[1]))
    assert checked == [(107, 108), (104, 105), (116, 118), (111, 113)]

    # On the reset geodesics compute distance to a switch where unrestricted raw
    # moves can cease, and a chosen lower-wheel macro certificate already costs R(s).
    geodesic = {s for s, w in unrestricted.items() if len(w) + rem[s] == rem[full]}
    switch_results = []
    for exc in [False, True]:
        wait = {}
        track = {}
        for s in sorted(geodesic, key=rem.__getitem__):
            if certificate(s, exc, False) == rem[s]:
                wait[s] = 0
            else:
                wait[s], track[s] = min((1 + wait[out[s]], out[s]) for out in adj
                                        if rem[out[s]] + 1 == rem[s])
        maximal_rank = max(size(s) for s in geodesic if wait[s] == 0)
        print('maximum geodesic switch rank with exception', exc, 'is', maximal_rank)
        for k in [8, 9]:
            h, first = min((wait[s], s) for s in geodesic if size(s) == k)
            last = first
            while last in track:
                last = track[last]
            print('rank', k, 'exception', exc, 'minimum raw geodesic steps after rank cut', h,
                  'start', hex(first), 'switch', hex(last), 'switch rank', size(last),
                  'remaining', rem[last])
            switch_results.append((maximal_rank, h))
    assert switch_results == [(1, 54), (1, 61), (2, 45), (2, 52)]


if __name__ == '__main__':
    main()
