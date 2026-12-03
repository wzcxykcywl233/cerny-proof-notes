"""Replay the near-saturated chain family and check shortest words on small tables."""
from collections import deque


def instance(r, e):
    if r < 3 or e < 2:
        raise ValueError("requires r >= 3, e >= 2")
    n = r + e
    states = tuple(range(n))
    fibre = tuple(x if x < r else 0 for x in states)
    rotation = tuple((fibre[x] + 1) % r for x in states)
    chain = list(states)
    chain[0] = r
    chain[r:n - 1] = range(r + 1, n)
    chain[n - 1] = 0
    early = list(fibre)
    early[n - 2] = 1
    late = list(fibre)
    late[n - 1] = 2
    return dict(f=fibre, p=rotation, a=tuple(chain), b=tuple(early), c=tuple(late))


def size(mask):
    return bin(mask).count('1')


def move(mask, row):
    out = 0
    while mask:
        bit = mask & -mask
        mask -= bit
        out |= 1 << row[bit.bit_length() - 1]
    return out


def breadth(start, rows, accept):
    dist = {start: 0}
    todo = deque([start])
    while todo:
        mask = todo.popleft()
        if accept(mask):
            return dist[mask]
        for row in rows:
            nxt = move(mask, row)
            if nxt not in dist:
                dist[nxt] = dist[mask] + 1
                todo.append(nxt)
    raise AssertionError("no accepting image")


def check(r, e):
    n = r + e
    table = instance(r, e)
    rows = tuple(table.values())
    full = (1 << n) - 1
    S = (1 << r) - 1
    first = breadth(S, rows, lambda T: size(move(T, table['f'])) < r)
    shortest = breadth(full, rows, lambda T: size(T) == 1)
    assert first == e
    assert e * (r - 1) <= shortest <= 1 + (r - 1) * (e + r - 1)
    # Each extension uses the adjacent covered pair, with a right rotation.
    # Construct the complete positive word by searching only these segments.
    collapse = [*('a' * (e - 1)), 'b']
    target = 1
    blocks = []
    while target != S:
        for k in range(r):
            block = [*collapse, *('p' * k)]
            pre = 0
            for s in range(r):
                q = s
                for c in block:
                    q = table[c][q]
                if target >> q & 1:
                    pre |= 1 << s
            if size(pre) > size(target):
                target = pre
                blocks.append(block)
                break
        else:
            raise AssertionError("directed cycle cut was not crossed")
    raw = ['f']
    for block in reversed(blocks):
        raw.extend(block)
    current = full
    for c in raw:
        current = move(current, table[c])
    assert size(current) == 1
    return first, shortest, len(raw)


if __name__ == '__main__':
    for r, e in ((3, 5), (4, 5), (5, 5), (5, 7), (7, 6), (8, 8)):
        d, rt, length = check(r, e)
        print(f'r={r} e={e} d={d} lower={(r-1)*e} shortest={rt} replay={length}')
