"""Construct Pin prefixes on actual transitions, replay the endpoint, check the fiber pair bound."""
from collections import deque
import argparse
import random

from two_sided_word import count, read_image, shortest


def apply_to_set(s, word, rows):
    for c in word:
        s = read_image(s, rows[c])
    return s


def path(starts, rows, call):
    parents = {s: None for s in starts}
    queue = deque(starts)
    while queue:
        s = queue.popleft()
        if call(s):
            w = []
            while parents[s] is not None:
                s, c = parents[s]
                w.append(c)
            return tuple(reversed(w))
        for c, row in enumerate(rows):
            t = read_image(s, row)
            if t not in parents:
                parents[t] = (s, c)
                queue.append(t)
    return None


def bridge(rows, w):
    n = len(rows[0])
    full = (1 << n) - 1
    t = len(w)
    firstrow = [apply_to_set(1 << i, w, rows) for i in range(n)]
    fibers = [firstrow.count(v) for v in set(firstrow)]
    if len(fibers) > 4:
        raise ValueError("entry rank exceeds four")
    separated = (n * n - sum(z * z for z in fibers)) // 2
    word = w
    sizes = [count(apply_to_set(full, word, rows))]
    for level in (4, 3):
        s = apply_to_set(full, word, rows)
        if count(s) < level:
            continue
        middle = path([s], rows, lambda x: count(apply_to_set(x, word, rows)) < level)
        assert middle is not None and len(middle) <= n - level + 1
        word = word + middle + word
        sizes.append(count(apply_to_set(full, word, rows)))
    s = apply_to_set(full, word, rows)
    assert count(s) <= 2 and len(word) <= 4 * t + 3 * n - 8
    suffix = path([s], rows, lambda z: count(z) == 1)
    assert suffix is not None and len(suffix) <= min(separated + t, n * (n - 1) // 2, len(word) + n - 1)
    result = word + suffix
    assert count(apply_to_set(full, result, rows)) == 1
    if t == 1 and n >= 7:
        assert len(result) <= (n - 1) ** 2
    return sizes, result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--samples", type=int, default=120)
    args = p.parse_args()
    for n in range(7, 13):
        rng = random.Random(42400 + n)
        done = 0
        high = 0
        for _ in range(args.samples):
            labels = rng.sample(range(n), 4)
            f = labels + rng.choices(labels, k=n - 4)
            rng.shuffle(f)
            a = list(range(n))
            rng.shuffle(a)
            rows = [f, a, [rng.randrange(n) for _ in range(n)]]
            if shortest(rows) is None:
                continue
            for entry in ((0,), (1, 0), (0, 2, 0)):
                sizes, result = bridge(rows, entry)
                high = max(high, len(result))
                done += 1
        print(n, done, high, flush=True)
    # Independent checks of the two publicly posted local obstructions.
    cyc = [[(i + 1) % 8 for i in range(8)], [1] + list(range(1, 8))]
    start = sum(1 << x for x in (1, 3, 5, 7))
    assert len(path([start], cyc, lambda s: count(s) < 4)) == 10
    c4 = [[1, 2, 3, 0], [0, 1, 2, 0]]
    assert len(shortest(c4)) == 9
    assert apply_to_set(15, (1, 0, 0, 1), c4) == 5
    assert len(path([5], c4, lambda s: count(s) == 1)) == 6


if __name__ == "__main__":
    main()
