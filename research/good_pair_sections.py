"""Exact checks for the good-pair entry and the cyclic order of actual images."""
from collections import deque
from heapq import heappop, heappush
from itertools import combinations, count, product
from math import gcd


def family(k, s):
    states = range(k * s)
    base = [x % k for x in states]
    rotate = [(x // k) * k + (x + 1) % k for x in states]
    tag = [(x - k) % (s * k) for x in states]
    gate = list(states)
    for x in states:
        if base[x] == 0 or x == k - 1:
            gate[x] = 0
        elif base[x] == k - 1:
            gate[x] = 2 * k - 1
    return [rotate, tag, gate], base


def pair(x, y):
    return (x, y) if x <= y else (y, x)


def weakly_cyclic(xs):
    return sum(x > y for x, y in zip(xs, xs[1:] + xs[:1])) <= 1


def verify_certificate(table, base, bad):
    states = range(len(base))
    for x, y in combinations(states, 2):
        if (x, y) not in bad:
            assert base[x] != base[y]
            for a in table:
                assert a[x] == a[y] or pair(a[x], a[y]) not in bad
    for j in (3, 4):
        for subset in combinations(states, j):
            if any(e in bad for e in combinations(subset, 2)):
                continue
            ordered = sorted(subset, key=base.__getitem__)
            assert all(weakly_cyclic([base[a[x]] for x in ordered]) for a in table)


def exit_classes(table, bad):
    pairs = sorted(bad)
    ids = {e: j + 1 for j, e in enumerate(pairs)}
    transitions = [[0] * len(table)]
    transitions.extend([[ids.get(pair(a[x], a[y]), 0) for a in table] for x, y in pairs])
    classes = [0] + [1] * len(pairs)
    while True:
        groups = {}
        refined = []
        for old, row in zip(classes, transitions):
            signature = (old, tuple(classes[v] for v in row))
            refined.append(groups.setdefault(signature, len(groups)))
        if classes == refined:
            break
        classes = refined
    quotient = [None] * (max(classes) + 1)
    for state, cl in enumerate(classes):
        quotient[cl] = tuple(classes[v] for v in transitions[state])
    return quotient


def entry_word(quotient):
    # State 0 is the absorbing exit; all other classes initially live.
    n = len(quotient)
    prev = [[] for _ in quotient]
    for x, row in enumerate(quotient):
        for a, y in enumerate(row):
            prev[y].append((x, a))
    distance, action = {0: 0}, {}
    queue = deque([0])
    while queue:
        y = queue.popleft()
        for x, a in prev[y]:
            if x not in distance:
                distance[x] = 1 + distance[y]
                action[x] = a
                queue.append(x)
    assert len(distance) == n
    live, word = set(range(1, n)), []
    while live:
        x = min(live, key=lambda u: (distance[u], u))
        assert distance[x] <= n - len(live)
        while x:
            a = action[x]
            word.append(a)
            x = quotient[x][a]
            live = {quotient[y][a] for y in live} - {0}
    return tuple(word)


def image(subset, letter):
    return frozenset(letter[x] for x in subset)


def apply_word(subset, word, table):
    for a in word:
        subset = image(subset, table[a])
    return subset


def independent(row, basis):
    """Fraction-free elimination with sparse integer rows."""
    while row:
        p = min(row)
        if p not in basis:
            basis[p] = row
            return True
        prior = basis[p]
        u, v = prior[p], row[p]
        keys = row.keys() | prior.keys()
        reduced = {k: u * row.get(k, 0) - v * prior.get(k, 0) for k in keys}
        row = {k: x for k, x in reduced.items() if x}
        divisor = 0
        for x in row.values():
            divisor = gcd(divisor, x)
        if divisor > 1:
            row = {k: x // divisor for k, x in row.items()}
    return False


def minimum_suffix(table, base, initial, prices, use_basis):
    serial = count()
    queue = [(0, next(serial), initial, ())]
    settled, basis = set(), {}
    r = len(base)
    while queue:
        cost, _, subset, word = heappop(queue)
        if subset in settled:
            continue
        settled.add(subset)
        if len(subset) == 1:
            return cost, word
        if use_basis:
            ordered = sorted(subset, key=base.__getitem__)
            row = {r * r: 1}
            for x, y in zip(ordered, ordered[1:] + ordered[:1]):
                row[r * x + y] = 1
            if not independent(row, basis):
                continue
        for a, letter in enumerate(table):
            child = image(subset, letter)
            if child not in settled:
                heappush(queue, (cost + prices[a], next(serial), child, word + (a,)))
    raise AssertionError("the tested image has no synchronizing suffix")


def verify_small_sequences():
    for values in product(range(3), repeat=6):
        xs = list(values)
        tested = all(weakly_cyclic([xs[i] for i in index])
                     for index in combinations(range(len(xs)), 4))
        assert tested == weakly_cyclic(xs)


def run(k, s, exact):
    table, base = family(k, s)
    full = frozenset(range(k * s))
    bad = {e for e in combinations(full, 2) if base[e[0]] == base[e[1]]}
    verify_certificate(table, base, bad)
    quotient = exit_classes(table, bad)
    assert len(quotient) == k + 1
    prefix = entry_word(quotient)
    initial = apply_word(full, prefix, table)
    assert not any(pair(x, y) in bad for x, y in combinations(initial, 2))
    sweep = (2,) + (0, 0, 2) * ((k + 1) // 2 - 1)
    check = apply_word(full, sweep, table)
    assert len({base[x] for x in check}) == len(check)
    # Explicitly choose the base and tag rotations from each surviving image.
    selected = min(check)
    motion = []
    for _ in range(k - 1):
        step = (0,) * ((k - 1 - base[selected]) % k)
        tag_rotations = selected // k
        step += (1,) * tag_rotations
        step += (2,)
        selected = next(iter(apply_word({selected}, step, table)))
        check = apply_word(check, step, table)
        motion.extend(step)
    assert len(check) == 1
    assert len(motion) <= (k - 1) * (k + s - 1)
    optimal = (2, 1, 2) + ((0,) * (k - 1) + (2,)) * (k - 2)
    assert len(optimal) == (k - 1) ** 2 + 2
    assert len(apply_word(full, optimal, table)) == 1
    report = f"k={k} s={s} r={len(full)} bad={len(bad)} exit_languages={k} entry={len(prefix)}"
    if exact:
        for rotation_price, tag_price, gate_price in (
            (1, 1, 1), (2, 1, 3), (1, k - 1, 2), (1, 3 * k, 2)
        ):
            prices = (rotation_price, tag_price, gate_price)
            observed, _ = minimum_suffix(table, base, full, prices, False)
            baseline = (k - 1) * ((k - 2) * rotation_price + gate_price)
            expected = baseline + gate_price + min(tag_price, (k - 1) * rotation_price)
            assert observed == expected
        for prices in ((1, 1, 1), (1, 3, 2)):
            oracle, _ = minimum_suffix(table, base, initial, prices, False)
            cost, word = minimum_suffix(table, base, initial, prices, True)
            assert oracle == cost and len(apply_word(initial, word, table)) == 1
            if prices == (1, 1, 1):
                rt, _ = minimum_suffix(table, base, full, prices, False)
                assert rt == len(optimal) <= len(sweep) + len(motion)
                report += f" entry_rank={len(initial)} exact_suffix={cost} exact_rt={rt}"
    print(report)


if __name__ == "__main__":
    verify_small_sequences()
    for k, s, exact in ((4, 2, True), (6, 2, True), (8, 2, True), (6, 3, True), (5, 5, True),
                        (7, 7, False)):
        run(k, s, exact)
