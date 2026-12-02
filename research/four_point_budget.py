"""Check four-point counts, marked-pair charging, and safe reconstruction."""
from fractions import Fraction
from itertools import combinations
from collections import defaultdict
from heapq import heapify, heappop, heappush
from random import Random


def rank(s):
    return bin(s).count("1")


def subsets(mask, k):
    bits = [1 << i for i in range(mask.bit_length()) if mask >> i & 1]
    return [sum(part) for part in combinations(bits, k)]


def reverse_paths(vertices, goals, successor, costs):
    back = defaultdict(list)
    for s in vertices:
        for a, c in enumerate(costs):
            t = successor(s, a)
            if t is not None:
                back[t].append((s, a, c))
    dist = {s: 0 for s in goals}
    todo = [(0, s) for s in goals]
    heapify(todo)
    choice = {}
    while todo:
        d, v = heappop(todo)
        if d != dist[v]:
            continue
        for u, a, c in back[v]:
            if d + c < dist.get(u, float("inf")):
                dist[u] = d + c
                choice[u] = a
                heappush(todo, (d + c, u))
    return dist, choice


def run(maps, costs, price):
    n = len(maps[0])
    allmask = (1 << n) - 1
    whole = range(1, allmask + 1)
    actions = [[0] * (allmask + 1) for _ in maps]
    for a, row in enumerate(maps):
        for s in whole:
            b = s & -s
            actions[a][s] = actions[a][s ^ b] | (1 << row[b.bit_length() - 1])
    apply = lambda s, a: actions[a][s]
    singles = subsets(allmask, 1)
    dist, choose = reverse_paths(whole, singles, apply, costs)
    if allmask not in dist:
        return None
    tuples = [(x, s) for x in singles for s in whole
              if not x & s and rank(s) <= 3]

    def separate(pair, a):
        x, group = pair
        x, group = apply(x, a), apply(group, a)
        return None if x & group else (x, group)

    sep, _ = reverse_paths(tuples, [s for s in tuples if rank(s[1]) == 1],
                           separate, costs)
    # One trial budget suffices to test whether the numerical certificate passes.
    trial = 3 * max(costs) * n * n
    bad = {}
    helpful = {}
    hard = set()
    for f in subsets(allmask, 4):
        for x in subsets(f, 1):
            if sep.get((x, f ^ x), float("inf")) > trial:
                bad[f] = x
                break
        for k in (2, 3, 4):
            for group in subsets(f, k):
                if dist[group] <= (k - 1) * price:
                    helpful[f] = group
                    break
        if f not in bad and f not in helpful:
            hard.add(f)
    certificate = ((n-1)*price + 2 * max(costs) * len(subsets(allmask, 2))
                   + Fraction(2 * (n-3), n-2) * max(costs) * len(hard))
    if certificate > trial:
        return (False, len(hard), 0, 0, 0, 0)
    def word(s):
        ans = []
        while rank(s) > 1:
            a = choose[s]
            ans.append(a)
            s = apply(s, a)
        return ans
    s = actual = allmask
    paid = discarded = tracked = 0

    def consume(a):
        nonlocal s, actual, paid
        s, actual, paid = apply(s, a), apply(actual, a), paid + costs[a]

    def opportunity(s):
        quartets = subsets(s, 4)
        for f in quartets:
            if f in bad:
                return (bad[f], False)
        for f in quartets:
            if f in helpful:
                return (helpful[f], True)
        return None

    while rank(s) >= 4:
        old = rank(s)
        action = opportunity(s)
        if action is None:
            p = min(subsets(s, 2), key=dist.__getitem__)
            w = word(p)
            marked = set()
            for a in w:
                if opportunity(s) is not None:
                    break
                families = {f for f in subsets(s, 4) if f & p == p}
                assert families.issubset(hard) and not families & marked
                marked.update(families)
                tracked += 1
                p = apply(p, a)
                consume(a)
            action = opportunity(s)
        assert action is not None
        group, use = action
        if use:
            for a in word(group):
                consume(a)
        else:
            s ^= group
            discarded += 1
        assert rank(s) < old
    while rank(s) > 1:
        for a in word(min(subsets(s, 2), key=dist.__getitem__)):
            consume(a)
    assert dist[allmask] <= paid <= certificate and rank(actual) == 1
    return (True, len(hard), tracked, discarded, paid, dist[allmask])


if __name__ == "__main__":
    rand = Random(106)
    total = accepted = long = deletions = 0
    for n in range(4, 11):
        for i in range(18):
            maps = [[(v+1) % n for v in range(n)],
                    [0 if v == n-1 else v for v in range(n)]]
            if i:
                maps = [rand.sample(range(n), n),
                        [rand.randrange(n) for _ in range(n)]]
            ans = run(maps, [1, 1 + i % 3], 1 + i % 3)
            if ans is None:
                continue
            total += 1
            accepted += int(ans[0])
            long += ans[2]
            deletions += ans[3]
            if not i:
                print("C", n, ans)
    print("sync instances", total, "certified", accepted,
          "charged stations", long, "free deletions", deletions)

