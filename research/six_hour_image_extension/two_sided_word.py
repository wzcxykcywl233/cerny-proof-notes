"""Find shortest-budget two-ended certificates on a specified reset word, replay each cut."""
from collections import deque
import argparse
import json
import random


def count(bits):
    return bin(bits).count("1")


def read_image(mask, row):
    result = 0
    while mask:
        bit = mask & -mask
        result |= 1 << row[bit.bit_length() - 1]
        mask ^= bit
    return result


def pull(mask, row):
    return sum(1 << i for i, v in enumerate(row) if (1 << v) & mask)


def shortest(rows):
    full = (1 << len(rows[0])) - 1
    parents = {full: None}
    queue = deque([full])
    while queue:
        s = queue.popleft()
        if s & (s - 1) == 0:
            w = []
            while parents[s] is not None:
                s, u = parents[s]
                w.append(u)
            return tuple(reversed(w))
        for c, row in enumerate(rows):
            t = read_image(s, row)
            if t not in parents:
                parents[t] = (s, c)
                queue.append(t)
    return None


def wordslices(rows, word):
    n = len(rows[0])
    prefix = [(1 << n) - 1]
    for c in word:
        prefix.append(read_image(prefix[-1], rows[c]))
    assert count(prefix[-1]) == 1
    suffix = [prefix[-1]]
    for c in reversed(word):
        suffix.append(pull(suffix[-1], rows[c]))
    return prefix, suffix


def budget_route(rows, word, budget, both=True, retain=True):
    n = len(rows[0])
    prefix, suffix = wordslices(rows, word)
    length = len(word)
    pending = [[(0, 0)]] + [[] for _ in range(length)]
    parents = {(0, 0): None}
    excess = {(0, 0): n - 1}
    for used in range(length + 1):
        for i, j in pending[used]:
            e = excess[i, j]
            if not e:
                if not retain:
                    return True
                chain = []
                x = i, j
                while x is not None:
                    chain.append((x[0], x[1], excess[x]))
                    x = parents[x]
                chain.reverse()
                # If a shorter contiguous-span deletion already resets, mark explicitly.
                assert all(chain[k][2] > chain[k + 1][2] for k in range(len(chain) - 1))
                return chain
            bound = min(1 if used == 0 else budget, length - used)
            for delta in range(1, bound + 1):
                for left in range(delta + 1) if both else (0, delta):
                    x = i + left, j + delta - left
                    if x in parents:
                        continue
                    z = count(prefix[x[0]] & ~suffix[x[1]])
                    if z < e:
                        parents[x] = (i, j)
                        excess[x] = z
                        pending[used + delta].append(x)
    return None


def optimum(rows, word, both=True):
    if len(word) == 0:
        return (0, [(0, 0, 0)])
    lo, hi = 0, max(1, len(word))
    if not budget_route(rows, word, hi, both, False):
        return (None, None)
    while hi - lo > 1:
        m = (hi + lo) // 2
        if budget_route(rows, word, m, both, False):
            hi = m
        else:
            lo = m
    return hi, budget_route(rows, word, hi, both)


def cerny(n):
    return [tuple((x + 1) % n for x in range(n)), tuple(0 if x == n - 1 else x for x in range(n))]


def cerny_word(n):
    return tuple([1] + ([0] * (n - 1) + [1]) * (n - 2))


def small_tests():
    for n in range(3, 11):
        rows = cerny(n)
        word = cerny_word(n)
        b, route = optimum(rows, word, False)
        assert b <= n and len(word) == (n - 1) ** 2
        assert b == n  # all n-2 blocks after the forced first drop must use n steps
        print("C", n, len(word), b, len(route) - 1)
    example = [(3, 1, 2, 0, 0), (2, 4, 0, 1, 3)]
    w = tuple("ab".index(c) for c in "abbababbaababba")
    for both in (False, True):
        print("five-state switch example", both, optimum(example, w, both))


if __name__ == "__main__":
    small_tests()
