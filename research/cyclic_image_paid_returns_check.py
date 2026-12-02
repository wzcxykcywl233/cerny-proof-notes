"""Independently search actual words with simultaneous length and expensive-use caps."""
from collections import deque
from itertools import product
from math import isqrt
from random import Random


def size(mask):
    return bin(mask).count("1")


def divisor_count(m):
    return sum(1 + (d * d != m) for d in range(1, isqrt(m) + 1) if m % d == 0)


def prime_power(m):
    p = next((p for p in range(2, isqrt(m) + 1) if m % p == 0), m)
    v = m
    while v % p == 0:
        v //= p
    return p if v == 1 else None


def valuation(n, p):
    z = 0
    while n % p == 0:
        n //= p
        z += 1
    return z


def inverse(row, target):
    return sum(1 << i for i, y in enumerate(row) if target >> y & 1)


def make_tables(rows):
    m = len(rows[0])
    return [[inverse(row, s) for s in range(1 << m)] for row in rows]


def can_reset(inv):
    full = len(inv[0]) - 1
    seen, todo = {1}, deque([1])
    while todo:
        s = todo.popleft()
        if s == full:
            return True
        for table in inv:
            t = table[s]
            if t not in seen:
                seen.add(t)
                todo.append(t)
    return False


def grow(inv, s, cap, m):
    start = (s, 0)
    todo = deque([(start, 0)])
    parent = {start: None}
    while todo:
        key, steps = todo.popleft()
        mask, spent = key
        if size(mask) > size(s):
            word = []
            while parent[key] is not None:
                key, action = parent[key]
                word.append(action)
            return mask, word
        if steps == 2 * (m - 1):
            continue
        for a, table in enumerate(inv):
            new_cost = spent + (a != 0)
            nxt = (table[mask], new_cost)
            if new_cost <= cap and nxt not in parent:
                parent[nxt] = (key, a)
                todo.append((nxt, steps + 1))
    return None


def check(rows):
    m = len(rows[0])
    inv = make_tables(rows)
    if not can_reset(inv):
        return 0, 0
    p = prime_power(m)
    full = (1 << m) - 1
    answers = {}
    for s in range(1, full):
        k = size(s)
        cap = 1 + valuation(k, p) if p else divisor_count(m) - 1
        ans = grow(inv, s, cap, m)
        assert ans is not None, (rows, s, cap)
        target, word = ans
        verify = s
        for a in reversed(word):
            verify = inv[a][verify]
        assert verify == target and len(word) <= 2 * (m - 1)
        assert sum(a != 0 for a in word) <= cap
        answers[s] = ans
    s = 1
    reset = []
    while s != full:
        s, word = answers[s]
        reset = word + reset
    image = set(range(m))
    for a in reset:
        image = {rows[a][i] for i in image}
    assert image == {0}
    bound = ((m - 1) + (m - 1) // (p - 1) - valuation(m, p)
             if p else (m - 1) * (divisor_count(m) - 1))
    assert sum(a != 0 for a in reset) <= bound
    return 1, len(answers)


def cycle(m):
    return tuple((x + 1) % m for x in range(m))


def main():
    machines = targets = 0
    rng = Random(3601)
    for f in product(range(4), repeat=4):
        n, k = check([cycle(4), f])
        machines += n
        targets += k
    for m in (5, 6, 7, 8, 9, 10, 12):
        for _ in range(5):
            rows = [cycle(m)] + [tuple(rng.randrange(m) for _ in range(m)) for _ in range(2)]
            n, k = check(rows)
            machines += n
            targets += k
    for m in (4, 8, 16, 32, 64):
        f = (1, 2, *range(2, m))
        even = sum(1 << i for i in range(0, m, 2))
        odd = ((1 << m) - 1) ^ even
        assert all(size(inverse(f, s)) == m // 2 for s in (even, odd))
        assert size(inverse(f, inverse(f, even))) == m // 2 + 1
    print(f"{machines} synchronizing tables, {targets} proper target subsets, all words replayed")
    print("One expensive use insufficient at the parity cut for orders 4, 8, 16, 32 and 64")


if __name__ == "__main__":
    main()
