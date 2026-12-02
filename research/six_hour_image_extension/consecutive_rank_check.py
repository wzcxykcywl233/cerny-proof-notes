"""Replay every adjacent rank, and compute hard-target costs by a reverse search on real letters."""
import argparse
from collections import deque
from two_sided_word import count, pull, read_image


def table(m):
    d = 2 * m
    # Numeric order along the single full circle, first all tag-0, then all tag-1.
    a = [(x + 1) % (2 * d) for x in range(2 * d)]
    f = [(x % d) % m + d * (x // d) for x in range(2 * d)]
    swap = list(range(d))
    swap[m - 2], swap[m - 1] = swap[m - 1], swap[m - 2]
    b = [swap[x % d] for x in range(2 * d)]
    z = [0 if x == d else x for x in range(2 * d)]
    return dict(a=a, b=b, f=f, z=z)


def read(x, word, rows):
    for ch in word:
        x = read_image(x, rows[ch])
    return x


def erase(state, m):
    n = 4 * m
    shift = (2 * m - state) % n
    return "a" * shift + "z" + "a" * ((-shift) % n)


def selected_route(m, rows):
    d = 2 * m
    n = 2 * d
    full = (1 << n) - 1
    x = full
    action = []
    for i in range(d):
        action.append(erase(i + (d if i < m else 0), m))
    action.extend(("f" if i == 0 else "") + erase(i + d, m) for i in range(m))
    h = "a" * (m - 1) + "bf"
    action.extend([h + "b"] * (m - 2) + [h])
    for w in action:
        y = read(x, w, rows)
        assert count(y) == count(x) - 1
        assert len(w) <= n + 2
        x = y
    assert count(x) == 1 and len(action) == n - 1
    return sum(map(len, action)), max(map(len, action))


def qualifying(y, m, adjacent, arcs):
    d = 2 * m
    mask = (1 << d) - 1
    y0, y1 = y & mask, y >> d
    proj, dup = y0 | y1, y0 & y1
    if not adjacent and proj == mask:
        return True
    return any((arc & ~proj) == 0 and (arc & dup) for arc in arcs)


def reverse_costs(m, rows, check_sources=False):
    d = 2 * m
    n = 2 * d
    full = (1 << n) - 1
    target = sum(1 << i for i in range(0, d, 2))
    arcs = {sum(1 << ((j + i) % d) for i in range(m)) for j in range(d)}
    if check_sources:
        q = deque([full])
        images = {full}
        while q:
            s = q.popleft()
            for row in rows.values():
                z = read_image(s, row)
                if z not in images:
                    q.append(z)
                    images.add(z)
        assert target in images
        assert {count(x) for x in images} == set(range(1, n + 1))
        # Mark all masks containing a genuine source; subset zeta transform in O(n 2^n).
        indicators = [[False] * (full + 1) for _ in range(2)]
        for x in images:
            if count(x) > m:
                indicators[0][x] = True
            if count(x) == m + 1:
                indicators[1][x] = True
        for column in indicators:
            for i in range(n):
                for z in range(full + 1):
                    if z & (1 << i) and column[z ^ (1 << i)]:
                        column[z] = True
        for z in range(full + 1):
            for adjacent in (False, True):
                assert indicators[adjacent][z] == qualifying(z, m, adjacent, arcs)
    todo = deque([target])
    depths = {target: 0}
    answer = [None, None]
    while todo:
        x = todo.popleft()
        depth = depths[x]
        for adjacent in (False, True):
            if answer[adjacent] is None and qualifying(x, m, adjacent, arcs):
                answer[adjacent] = depth
        if all(v is not None for v in answer):
            break
        for row in rows.values():
            y = pull(x, row)
            if y not in depths:
                todo.append(y)
                depths[y] = depth + 1
    assert answer[0] is not None and answer[0] <= answer[1]
    assert answer[0] >= m * m // 2 - (m - 1)
    return answer, len(depths)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exact-through", type=int, default=8)
    args = p.parse_args()
    for m in range(2, 81, 2):
        rows = table(m)
        length, longest = selected_route(m, rows)
        if m <= args.exact_through:
            vals, explored = reverse_costs(m, rows, check_sources=m <= 4)
            print("m", m, "e,e+1", vals, "reverse masks", explored, "selected word", length, "max block", longest, flush=True)
        elif m in (10, 20, 40, 80):
            print("m", m, "selected word", length, "max block", longest, flush=True)


if __name__ == "__main__":
    main()
