"""Audit the crossed two-port table on every reachable target."""
from simultaneous_port_images_check import (
    table, mask, graph, pop, distances, raw_certificate, frame, image,
)


def audit():
    p = 11
    h = {0: 3, 2: 3}
    a, f = table(p, h)
    f[0], f[2] = f[2], f[0]
    rows = (a, f)
    full = set(range(2 * p))
    F = frame(p, h)
    source = image(full, "f" + "a" * 9, rows)
    assert source == frame(p, h, 9)
    assert image(source, "f", rows) == F - {p + 2}
    edges, prefix_tree = graph(rows)
    expected = {mask(full)}
    for t in range(p):
        top = mask(frame(p, h, t))
        s = top
        while s:
            expected.add(s)
            s = (s - 1) & top
    assert set(edges) == expected
    worst = 0
    for rank in range(1, p + 1):
        d, parents = distances(edges, (s for s in edges if pop(s) > rank), min_rank=rank)
        for s in edges:
            if pop(s) == rank:
                initial, larger, word, end = raw_certificate(rows, prefix_tree, s, parents)
                assert mask(end) == s and len(larger) > rank
                worst = max(worst, d[s])
    assert worst <= 3 * p
    print(f"Crossed two ports p={p}: targets={len(expected)-1}, exact worst onto={worst}")


if __name__ == "__main__":
    audit()
