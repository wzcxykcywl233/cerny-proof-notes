"""Replay two-cycle flow obstructions and the reset route in arXiv:1608.01268, §2.

Python 3.8+. Run with --words for shortest witness words in forward reading order.
Bounds are proved in the note/paper; finite breadth-first searches only certify
the individual rows printed here.
"""
import argparse
from collections import deque
from fractions import Fraction

weight = getattr(int, "bit_count", lambda n: bin(n).count("1"))


def raw_rows(m):
    """0-based translation of q_1,...,q_(2m-1) from §2."""
    n = 2 * m - 1
    a = list(range(1, n + 1))
    a[m - 1], a[n - 1] = 0, m
    b = list(range(m - 1)) + [n - 1] + list(range(m - 2)) + [m - 1]
    return {"a": a, "b": b}


def bit_action(row, inverse=False):
    """Union one-letter images/preimages from the raw transition table."""
    bits = [0] * len(row)
    for x, y in enumerate(row):
        src, dst = (y, x) if inverse else (x, y)
        bits[src] |= 1 << dst
    chunks = []
    for start in range(0, len(bits), 8):
        lut = [0]
        for singleton in bits[start:start + 8]:
            lut.extend([value | singleton for value in lut])
        chunks.append(lut)
    def apply(mask):
        result = 0
        for lut in chunks:
            result |= lut[mask & 255]
            mask >>= 8
        return result
    return apply


def shortest(start, actions, goal, inverse):
    parents = {start: None}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        if goal(current):
            trace = []
            end = current
            while parents[current] is not None:
                current, letter = parents[current]
                trace.append(letter)
            # For inverse BFS each edge prepends a letter to the forward word.
            if not inverse:
                trace.reverse()
            return "".join(trace), end
        for letter, action in actions.items():
            child = action(current)
            if child not in parents:
                parents[child] = current, letter
                queue.append(child)
    raise ValueError("No witness exists")


def apply_raw(rows, x, word):
    for letter in word:
        x = rows[letter][x]
    return x


def verify_flow_slope(c, inverse, upper):
    # Trailing a's fix U. A multi-source BFS starts at all first inverse gates.
    starts = {action(upper) for name, action in inverse.items() if name != "a"}
    distances = {mask: 1 for mask in starts}
    queue = deque(starts)
    q = weight(upper)
    min_length = {}
    while queue:
        current = queue.popleft()
        length = distances[current]
        delta = q - weight(current)
        min_length.setdefault(delta, length)
        assert (c + 2) * (c - 2 - delta) <= 2 * length
        for action in inverse.values():
            child = action(current)
            if child not in distances:
                distances[child] = length + 1
                queue.append(child)
    # Minimizing mean length subject to total mass one and mean delta zero
    # needs only a zero-delta point or a pair of opposite signs.
    candidates = [Fraction(min_length[0])] if 0 in min_length else []
    for pos, hpos in min_length.items():
        if pos <= 0:
            continue
        for neg, hneg in min_length.items():
            if neg < 0:
                candidates.append(Fraction(pos * hneg - neg * hpos, pos - neg))
    return len(distances), min(candidates) if candidates else None



def audit_nested_targets(m, rows):
    # Reverse the actual word, retaining each of the m phase boundaries.
    full = set(range(2 * m - 1))
    upper_tip = 2 * m - 2

    def reverse_word(target, word):
        for letter in reversed(word):
            target = {x for x in full if rows[letter][x] in target}
        return target

    target = reverse_word({0}, "a" * m + "b")
    for j in range(m - 1):
        expected = set(range(j + 1)) | {upper_tip} | set(range(m, m + max(0, j - 1)))
        assert target == expected
        if j < m - 2:
            target = reverse_word(target, "a" * (2 * m - 1) + "b")
    assert reverse_word(target, "bab") == full


def check(m, show_words, audit_flow):
    rows = raw_rows(m)
    audit_nested_targets(m, rows)
    n = 2 * m - 1
    full = (1 << n) - 1
    lower = (1 << m) - 1
    upper = full ^ lower
    forward = {a: bit_action(row) for a, row in rows.items()}
    inverse = {a: bit_action(row, True) for a, row in rows.items()}
    assert inverse['a'](lower) == lower and inverse['a'](upper) == upper
    assert inverse['b'](upper) == 1 << (m - 1)
    assert weight(inverse['b'](lower)) - m == m - 2
    positive, high = shortest(lower, inverse, lambda s: weight(s) > m, True)
    assert positive == 'b' and high == full ^ (1 << (m - 1))
    opposite, end = shortest(lower, inverse, lambda s: weight(s) < m, True)
    terminal = [apply_raw(rows, x, opposite) for x in range(n)]
    raw_preimage = sum(1 << x for x, y in enumerate(terminal) if lower >> y & 1)
    assert raw_preimage == end and n - weight(end) > m - 1
    assert len(opposite) >= 2 + m * ((m - 2) // 2)
    reset, sink = shortest(full, forward, lambda s: weight(s) == 1, False)
    assert set(apply_raw(rows, x, reset) for x in range(n)) == {sink.bit_length() - 1}
    first = 'bab' + 'a' * m + 'b'
    block = 'a' * (m - 1) + 'b' + 'a' * m + 'b'
    assert {apply_raw(rows, x, first) for x in range(n)} == set(range(m - 1))
    for i in range(2, m):
        assert {apply_raw(rows, x, block) for x in range(i)} == set(range(i - 1))
    # Hand-computed survivor configurations of the route in signed_family_ks.md.
    prefix, block_opt, finish = 'bab', 'a' * (2 * m - 1) + 'b', 'a' * m + 'b'
    upper_tip = n - 1
    assert {apply_raw(rows, x, prefix) for x in range(n)} == set(range(m - 1)) | {upper_tip}
    for i in range(2, m):
        survivors = set(range(i)) | {upper_tip}
        assert {apply_raw(rows, x, block_opt) for x in survivors} == set(range(i - 1)) | {upper_tip}
    assert {apply_raw(rows, x, finish) for x in (0, upper_tip)} == {0}
    assert len(prefix + block_opt * (m - 2) + finish) == len(reset) == 2 * m * m - 3 * m + 4
    reset_length = len(first) + (m - 2) * len(block)
    assert reset_length == 2 * m * m - 2 * m + 2
    greedy_upper = m * m - m + 2 if m % 2 else m * m - 3 * m // 2 + 4
    assert len(opposite) <= greedy_upper
    print(m, n, m - 2, len(opposite), m - weight(end), len(reset), reset_length)
    if audit_flow:
        count, minimum = verify_flow_slope(m - 2, inverse, upper)
        print(f'  singular preimage sets audited = {count}; minimum conditional mean = {minimum}')
    if show_words:
        points = [x + 1 for x in range(n) if end >> x & 1]
        one_based_high = [x + 1 for x in range(n) if high >> x & 1]
        print(f'  positive = {positive}\n  positive preimage (1-based) = {one_based_high}')
        print(f'  opposite = {opposite}\n  opposite preimage (1-based) = {points}\n  reset = {reset}')


def check_multigate():
    from itertools import product

    # All allowed gates on the same table, including every way of rewiring
    # the free exits. The cases have 6 and 64 distinct gates, respectively.
    for p, q, c in [(5, 4, 2), (7, 6, 3)]:
        n = p + q
        a = list(range(1, n + 1))
        a[p - 1], a[-1] = 0, p
        inverse = {'a': bit_action(a, True)}
        upper = ((1 << q) - 1) << p
        for i, exits in enumerate(product(list(range(p)) + [n - 1], repeat=q - 1 - c)):
            g = list(range(p - 1)) + [n - 1] + list(range(c)) + list(exits) + [p - 1]
            inv = bit_action(g, True)
            assert len(set(g)) < n and q - weight(inv(upper)) >= c
            inverse[i] = inv
        number, minimum = verify_flow_slope(c, inverse, upper)
        print(f'  multi-gate p={p} q={q} c={c} gates={len(inverse)-1} audited={number} minimum={minimum}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--min-m', default=3, type=int)
    parser.add_argument('--max-m', default=10, type=int)
    parser.add_argument('--words', action='store_true')
    parser.add_argument('--audit-flow', action='store_true', help='exhaust all U preimages after a b')
    parser.add_argument('--multigate', action='store_true', help='audit two full multi-gate alphabets')
    args = parser.parse_args()
    if not 3 <= args.min_m <= args.max_m:
        parser.error('require 3 <= min-m <= max-m')
    print('m states delta_b opposite_length absolute_negative_delta shortest_reset constructed_reset')
    for m in range(args.min_m, args.max_m + 1):
        check(m, args.words, args.audit_flow)
    if args.multigate:
        check_multigate()
