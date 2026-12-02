"""Build and replay balanced inverse-growth words on the three-letter simultaneous-split family."""
import argparse
from itertools import product


def size(bits):
    return bin(bits).count("1")


def make_table(s, m):
    n = s * m
    a, c, f = [], [], []
    for x in range(n):
        i, j = divmod(x, m)
        a.append(i * m + (j + 1) % m if i == 0 else x)
        c.append(((i + 1) % s) * m + j)
        f.append(x if i % 2 or j == 0 else (i + 1) * m)
    return {"a": a, "c": c, "f": f}


def pre(bits, row):
    return sum(1 << i for i, target in enumerate(row) if bits >> target & 1)


def forward(bits, row):
    out = 0
    while bits:
        one = bits & -bits
        out |= 1 << row[one.bit_length() - 1]
        bits ^= one
    return out


def route(s, m, target, rows):
    n = s * m
    mask = (1 << m) - 1
    original = target
    words = []
    while size(target) < n:
        counts = [size((target >> (i * m)) & mask) for i in range(s)]
        low = min(counts)
        assert max(counts) - low <= 1
        # Shift a low -> high directed edge onto an even -> odd source pair.
        if max(counts) > low:
            edge = next(i for i in range(s) if counts[i] == low and counts[(i + 1) % s] > low)
            g = "" if edge % 2 == 0 else "c"
            pivot = edge if not g else (edge - 1) % s
        else:
            g = ""
            pivot = 0
        aligned = pre(target, rows["c"]) if g else target
        counts = [size((aligned >> (i * m)) & mask) for i in range(s)]
        # For each disjoint destination pair independently realize the promised counts.
        shifts = [0] * s
        for i in range(0, s, 2):
            want = counts[i] + int(i == pivot)
            z = next(
                (u, v)
                for u, v in product(range(m), repeat=2)
                if ((aligned >> (i * m + u)) & 1)
                + (m - 1) * ((aligned >> ((i + 1) * m + v)) & 1) >= want
            )
            shifts[i], shifts[i + 1] = z
        r = "".join("a" * shifts[(-t) % s] + "c" for t in range(s))
        edge_word = "f" + r + g
        pulled = target
        for letter in reversed(edge_word):
            pulled = pre(pulled, rows[letter])
        keep = 0
        for i in range(s):
            points = (pulled >> (i * m)) & mask
            for _ in range(counts[i] + int(i == pivot)):
                assert points, (s, m, i, counts, shifts, edge_word)
                one = points & -points
                keep |= one << (i * m)
                points ^= one
        assert size(keep) == size(target) + 1
        assert len(edge_word) <= n + max(2 * s - 1, n - s)
        target = keep
        words.append(edge_word)
    word = "".join(reversed(words))
    actual = (1 << n) - 1
    for ch in word:
        actual = forward(actual, rows[ch])
    assert actual and actual & ~original == 0
    assert len(word) <= (n - size(original)) * (n + max(2 * s - 1, n - s))
    return len(word)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--all-small", action="store_true")
    args = p.parse_args()
    examples = [(4, 3), (4, 5), (6, 3), (8, 6), (12, 9)]
    for s, m in examples:
        rows = make_table(s, m)
        targets = [1 << i for i in range(s * m)]
        if args.all_small and (s, m) == (4, 3):
            targets = [
                x for x in range(1, 1 << (s * m))
                if max(cs := [size(x >> (i * m) & ((1 << m) - 1)) for i in range(s)]) - min(cs) <= 1
            ]
        lengths = [route(s, m, x, rows) for x in targets]
        print(s, m, len(targets), min(lengths), max(lengths), flush=True)


if __name__ == "__main__":
    main()
