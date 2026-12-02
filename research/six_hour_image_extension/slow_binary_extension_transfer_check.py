"""Check the binary lift on the reachable subset graph of its two raw letter rows."""
from collections import deque

from math import prod
from argparse import ArgumentParser


def dense(h):
    p = 2 * h + 1
    rotation = [(i + 1) % p + layer * p for layer in range(2) for i in range(p)]
    fold = [(p + i if layer == 0 else h) if i < h else i
            for layer in range(2) for i in range(p)]
    target = set(fold) - {fold[(h - 1) // 2]}
    return (rotation, fold), target


def circles(lengths):
    rotation, origins, terminals = [], [], []
    for length in lengths:
        base = len(rotation)
        origins.append(base)
        terminals.append(base + length - 1)
        rotation.extend(base + (i + 1) % length for i in range(length))
    n = len(rotation)
    interior = sorted(set(range(n)) - set(origins) - set(terminals))
    fold = list(range(n))
    for i, origin in enumerate(origins):
        fold[origin] = terminals[(i + 1) % len(origins)]
        fold[terminals[i]] = interior[0]
    for i, j in zip(interior, interior[1:]):
        fold[i] = j
    return (rotation, fold), set(range(n)) - set(terminals)


def lift(rows, target, q):
    n = len(rows[0])
    d = list(range(n, n + q - 1))
    w = n + q - 1
    operations = [list(row) + d for row in rows]
    operations.append([n] * n + d[1:] + [0])
    operations.append([n] * n + d)
    select = [x + ((j + 1) % 4) * w for j in range(4) for x in range(w)]
    execute = [operations[j][x] for j in range(4) for x in range(w)]
    return (select, execute), mask(target | set(d))


def mask(indices):
    return sum(1 << i for i in indices)


def many_marks_example():
    lengths = (13, 17, 19, 23)
    marks = (0, 1, 4)
    n = sum(lengths)
    starts = [sum(lengths[:i]) for i in range(len(lengths))]
    allowed = {start + j for start in starts for j in marks}
    target = {start + (j - 1) % p for start, p in zip(starts, lengths) for j in marks}
    rotation = [start + (j + 1) % p for start, p in zip(starts, lengths) for j in range(p)]
    fold = [0] * n
    reserved = set()
    assigned = set()
    for i, start in enumerate(starts):
        source = start + 2
        dest = starts[(i + 1) % len(lengths)]
        fold[source] = dest
        reserved.add(source)
        assigned.add(dest)
    for source, dest in zip(sorted(set(range(n)) - allowed - reserved), sorted(allowed - assigned)):
        fold[source] = dest
    assert set(fold) == allowed and {fold[i] for i in allowed} == {0}
    for p in lengths:
        assert max(len(set(marks) & {(j+tau) % p for j in marks}) for tau in range(1, p)) == 1
    loaded, encoded = lift((rotation, fold), target, q=3)
    assert len(loaded[0]) == 296 and bin(encoded).count("1") == 14
    # Check every candidate suffix up to the integer lower bound, before analyzing mid-word losses.
    first_eligible = prod(lengths[:3])
    for t in range(first_eligible - 1):
        retained = 2 + sum(len({(j+t+1) % p for j in marks} & set(marks)) for p in lengths)
        assert retained < 11
    start = apply(loaded, [1, 0])
    full_word = [1] * prod(lengths)
    assert mask(apply(loaded, full_word, start)) == encoded
    shortcut = apply(loaded, [1], apply(loaded, [1, 0, 0, 0]))
    assert mask(shortcut) & ~encoded == 0
    print("Many marks: 296 states, 14 target, no 11 retained before", first_eligible,
          "exact", len(full_word), "unrestricted 1")


def graph(rows, min_rank=1):
    n = len(rows[0])
    # A lookup per source byte keeps the high-rank 100-state examples inexpensive.
    tables = []
    for row in rows:
        chunks = []
        for offset in range(0, n, 8):
            cells = [0]
            for target in row[offset:offset + 8]:
                cells += [item | (1 << target) for item in cells]
            chunks.append(cells)
        tables.append(chunks)
    full = (1 << n) - 1
    ids, masks, edges, depths = {full: 0}, [full], [], [0]
    for i, item in enumerate(masks):
        src, target1, target2 = item, 0, 0
        for col1, col2 in zip(*tables):
            byte = src & 255
            target1 |= col1[byte]
            target2 |= col2[byte]
            src >>= 8
        outputs = []
        for dest in (target1, target2):
            if min_rank > 1 and bin(dest).count("1") < min_rank:
                outputs.append(-1)
                continue
            if dest not in ids:
                ids[dest] = len(masks)
                masks.append(dest)
                depths.append(depths[i] + 1)
            outputs.append(ids[dest])
        edges.append(tuple(outputs))
    return masks, edges, depths


def actual_profile(rows, target, min_rank=1):
    masks, edges, depths = graph(rows, min_rank)
    assert target in masks
    ranks = [bin(m).count("1") for m in masks]
    size = bin(target).count("1")
    queue = deque(i for i, r in enumerate(ranks) if r > size)
    dist = [-1] * len(edges)
    for i in queue:
        dist[i] = 0
    while queue:
        i = queue.popleft()
        for nxt in edges[i]:
            if nxt >= 0 and dist[nxt] == -1:
                dist[nxt] = dist[i] + 1
                queue.append(nxt)
    per_omitted = [float('inf')] * size
    for i, item in enumerate(masks):
        if item & ~target == 0 and dist[i] >= 0:
            omitted = size - ranks[i]
            per_omitted[omitted] = min(per_omitted[omitted], dist[i])
    for i in range(1, size):
        per_omitted[i] = min(per_omitted[i - 1], per_omitted[i])
    rt = min((v for r, v in zip(ranks, depths) if r == 1), default=None)
    return rt, per_omitted, len(masks)


def apply(rows, word, initial=None):
    subset = set(range(len(rows[0]))) if initial is None else initial
    for x in word:
        subset = {rows[x][i] for i in subset}
    return subset


def certificate(rows, target, q, dense_h=None, lengths=None):
    loaded, targetmask = lift(rows, target, q)
    n = len(rows[0])
    baseline = [1] + [0, 0, 0, 1] + ([0, 0, 1] * (q - 1) + [0, 0, 0, 1]) * (q - 2)
    assert len(baseline) == 1 + 3 * (q - 1) ** 2 + q - 1
    assert apply(loaded, baseline) == {n}
    tail_source = apply(loaded, [1, 0, 0, 0])
    assert len(tail_source) > bin(targetmask).count("1")
    assert mask(apply(loaded, [1], tail_source)) & ~targetmask == 0
    if dense_h is not None:
        h = dense_h
        source_word = [1, 0, 1] + [1] * (h - 1) + [0]
        # First execute on the full four layers, then execute f from layer 1;
        # after h-1 rotations of the original circle, prepare layer 1 again.
        source = apply(loaded, source_word)
        exact = [1] + ([1] * h + [0, 1]) * (h - 1)
        assert len(source) == bin(targetmask).count("1") + 1
        assert mask(apply(loaded, exact, source)) == targetmask
        assert len(exact) == h * h + h - 1
    if lengths is not None:
        source = apply(loaded, [1, 0])
        assert len(source) > bin(targetmask).count("1")
        assert mask(apply(loaded, [1] * prod(lengths), source)) == targetmask
    return loaded, targetmask


def run(name, rows, target, q, h=None, lengths=None, exhaustive=True):
    loaded, targetmask = certificate(rows, target, q, h, lengths)
    if not exhaustive:
        print(name, "raw words checked")
        return
    _, base, _ = actual_profile(rows, mask(target))
    rt, fees, reachable = actual_profile(loaded, targetmask)
    assert rt == 1 + 3 * (q - 1) ** 2 + q - 1 and fees[-1] == 1
    assert all(base[b] <= fees[b] <= 2 * base[b] - 1 for b in range(len(target) - 1))
    if h is not None:
        assert fees[0] == h * h + h - 1
    if lengths is not None:
        k = len(lengths)
        for b in range(k):
            assert fees[b] >= prod(lengths[:k - b])
        assert fees[0] == prod(lengths)
    print(name, "states", len(loaded[0]), "reachable", reachable, "rt", rt,
          "omission profile (first ten)", fees[:10], flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large-crt', action='store_true',
                        help='enumerate the rank band for all 0..3 omission budgets of the 3/4/5/7 model')
    args = parser.parse_args()
    for h in (3, 5, 7, 9, 11):
        rows, target = dense(h)
        run(f'dense h={h}', rows, target, h + 1, h=h, exhaustive=h <= 5)
    for lengths in ((3, 4), (3, 4, 5), (3, 4, 5, 7)):
        rows, target = circles(lengths)
        run(f'CRT {lengths}', rows, target, len(rows[0]), lengths=lengths,
            exhaustive=len(lengths) <= 3)
        if len(lengths) == 4 and args.large_crt:
            loaded, targetmask = lift(rows, target, len(rows[0]))
            cutoff = bin(targetmask).count("1") - 3
            _, fees, reachable = actual_profile(loaded, targetmask, cutoff)
            assert fees[0] == prod(lengths) and all(fees[b] >= prod(lengths[:4-b]) for b in range(4))
            print("CRT 3/4/5/7", "states", len(loaded[0]), "reachable at rank >=", cutoff,
                  reachable, "omission 0..3", fees[:4])
    many_marks_example()
