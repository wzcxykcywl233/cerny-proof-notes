"""Read the raw rows of the shared-component example and independently search small pairs."""
from collections import deque


def row(z, action, t, ell, k):
    kind, i = action
    if z < t:
        if kind == "move" and z == i:
            return (i + 1) % t
        if kind == "swap" and z in (i, i + 1):
            return z ^ 1
        if kind == "a":
            return t + z % ell
        if kind == "b" and z == t - 1:
            return t + 1
        return z
    j, x = divmod(z - t, ell)
    if kind == "u":
        return t + j * ell + (x + 1) % ell
    if kind == "v" and x == 0:
        return z + 1
    if kind == "a":
        return x if j == k - 1 else z + ell
    return z


def replay(t, ell, k):
    image = set(range(t + k * ell))
    steps = 0

    def read(kind, i=0):
        nonlocal steps, image
        image = {row(x, (kind, i), t, ell, k) for x in image}
        steps += 1

    def position():
        for i in range(t - 1):
            read("move", i)

    position()
    read("v")
    for _ in range(ell - 2):
        for _ in range(ell - 1):
            read("u")
        read("v")
    assert image == {t - 1} | {t + j * ell + 1 for j in range(k)}
    first = steps
    assert first == t - 1 + (ell - 1)**2
    for j in range(k):
        if j:
            for _ in range(k):
                read("a")
        position()
        read("b")
        assert len(image) == k - j
    assert steps == first + k * k + k * (t - 1)
    return first, steps


def exact_cross_pair(t, ell, k):
    h = (k + 1) // 2
    start = (t, t + h * ell)
    letters = ([(key, 0) for key in ("u", "v", "a", "b")] +
               [("move", i) for i in range(t)] + [("swap", i) for i in range(0, t, 2)])
    rows = [[row(x, action, t, ell, k) for x in range(t + ell * k)] for action in letters]
    todo = deque([(start, 0)])
    seen = {start}
    while todo:
        (x, y), depth = todo.popleft()
        if x == y:
            assert depth >= h * (t - ell)
            return depth
        for f in rows:
            pair = tuple(sorted((f[x], f[y])))
            if pair not in seen:
                seen.add(pair)
                todo.append((pair, depth + 1))
    raise AssertionError("unmergeable pair")


if __name__ == "__main__":
    for s in (2, 3):
        t, ell, k = 2 * s**6, s**4, s
        print("r, surviving rank, prefix, full word:", t + k * ell, k + 1, *replay(t, ell, k))
    for t, ell, k in ((8, 3, 3), (16, 4, 4), (24, 5, 6)):
        print("small-table hard pair:", (t, ell, k), exact_cross_pair(t, ell, k))
