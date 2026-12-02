"""Build a reset word using nonnegative combinations of indegree differences."""
from collections import Counter, deque
from itertools import product
from random import Random


def size(mask):
    return bin(mask).count("1")


def preimage(mask, row):
    return sum(1 << x for x, y in enumerate(row) if mask >> y & 1)


def image(mask, row):
    answer = 0
    for x, y in enumerate(row):
        if mask >> x & 1:
            answer |= 1 << y
    return answer


def apply_word(mask, rows, word, reverse=False):
    for a in (reversed(word) if reverse else word):
        mask = preimage(mask, rows[a]) if reverse else image(mask, rows[a])
    return mask


def components(n, arcs):
    adj = [set() for _ in range(n)]
    rev = [set() for _ in range(n)]
    for x, y in arcs:
        adj[x].add(y)
        rev[y].add(x)

    def reachable(start, graph):
        seen, todo = {start}, [start]
        for x in todo:
            for y in graph[x] - seen:
                seen.add(y)
                todo.append(y)
        return seen

    blocks, left = [], set(range(n))
    while left:
        x = min(left)
        block = reachable(x, adj) & reachable(x, rev)
        left -= block
        blocks.append(sum(1 << v for v in block))
    return tuple(blocks)


def prepare(rows, permutations, packets):
    n = len(rows[0])
    counts = [Counter(a) for a in rows]
    arcs = {}
    for packet in packets:
        # Repeated indices express positive integer weights.
        eta = [sum(counts[i][y] - 1 for i in packet) for y in range(n)]
        heads = [y for y in range(n) if eta[y] > 0]
        if len(heads) == 1:
            for x in range(n):
                if eta[x] < 0:
                    arcs[x, heads[0]] = (packet, ())
    if not arcs:
        return None
    queue = deque(arcs)
    while queue:
        pair = queue.popleft()
        packet, path = arcs[pair]
        for a in permutations:
            other = tuple(rows[a][x] for x in pair)
            if other not in arcs:
                arcs[other] = (packet, path + (a,))
                queue.append(other)
    blocks = components(n, arcs)
    depths = sorted(set(len(path) for _, path in arcs.values()))
    depth = next(j for j in depths
                 if components(n, (e for e, (_, p) in arcs.items() if len(p) <= j)) == blocks)
    assert all(size(preimage(block, a)) == size(block)
               for block in blocks for a in rows)
    arcs = {e: val for e, val in arcs.items() if len(val[1]) <= depth}
    return blocks, depth, arcs


def escape(mask, rows, blocks):
    def cuts(value):
        return any((value & block) not in (0, block) for block in blocks)

    if cuts(mask):
        return mask, ()
    pivots = {}

    def add(value):
        while value:
            bit = value.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = value
                return True
            value ^= pivots[bit]
        return False

    add((1 << len(rows[0])) - 1)
    add(mask)
    queue = deque([(mask, ())])
    while queue:
        state, path = queue.popleft()
        for i, row in enumerate(rows):
            dest = preimage(state, row)
            assert size(dest) == size(mask)
            if cuts(dest):
                assert len(path) + 1 <= len(blocks) - 1
                return dest, (i,) + path
            if add(dest):
                queue.append((dest, (i,) + path))
    return None


def extend(mask, rows, info):
    blocks, depth, arcs = info
    escaped = escape(mask, rows, blocks)
    if escaped is None:
        return None
    state, suffix = escaped
    for (x, y), (packet, path) in arcs.items():
        if state >> y & 1 and not state >> x & 1:
            middle = apply_word(state, rows, path, reverse=True)
            for a in packet:
                dest = preimage(middle, rows[a])
                if size(dest) > size(mask):
                    word = (a,) + path + suffix
                    assert len(word) <= depth + len(blocks)
                    assert dest == apply_word(mask, rows, word, reverse=True)
                    return dest, word, bool(suffix)
    raise AssertionError("missing incoming edge")


def construct(rows, info):
    n = len(rows[0])
    fiber, a, y = max((multiplicity, i, q) for i, row in enumerate(rows)
                     for q, multiplicity in Counter(row).items())
    full = (1 << n) - 1
    mask, word = preimage(1 << y, rows[a]), (a,)
    rounds = escapes = 0
    while mask != full:
        result = extend(mask, rows, info)
        if result is None:
            return None
        mask, piece, used_escape = result
        word = piece + word
        rounds += 1
        escapes += used_escape
    assert apply_word(full, rows, word) == 1 << y
    assert len(word) <= 1 + (n - fiber) * (info[1] + len(info[0]))
    return len(word), rounds, escapes


def fiber_example(k, m):
    n = (1 << k) * m
    rows = [tuple(((x // m) ^ (1 << bit))*m + x % m for x in range(n))
            for bit in range(k)]
    rows.append(tuple((x // m)*m + (x + 1) % m for x in range(n)))
    perms = tuple(range(len(rows)))
    packets = []
    for bit in range(k):
        other = m << bit
        packets.append((len(rows), len(rows) + 1))
        for head in (2, 3):
            row = []
            for x in range(n):
                y = other if x == 0 else (0 if x == other else x)
                row.append((head if y in (2, 3) else 0) if y < m else y)
            assert sum(v > 1 for v in Counter(row).values()) == 2
            rows.append(tuple(row))
    return rows, perms, packets


def pair_sync(rows):
    n = len(rows[0])
    merged = {(x, x) for x in range(n)}
    while True:
        more = {(x, y) for x in range(n) for y in range(x+1, n)
                if any(tuple(sorted((a[x], a[y]))) in merged for a in rows)}
        if more <= merged:
            return len(merged) == n*(n+1)//2
        merged |= more


if __name__ == "__main__":
    rng = Random(1927)
    checked = sets = neutral = 0
    for n in range(3, 8):
        rot = tuple((x + 1) % n for x in range(n))
        candidates = product(range(n), repeat=n) if n <= 4 else (
            tuple(rng.randrange(n) for _ in range(n)) for _ in range(220))
        for row in candidates:
            if sum(v > 1 for v in Counter(row).values()) != 1:
                continue
            rows = (rot, row)
            info = prepare(rows, (0,), ((1,),))
            result = construct(rows, info)
            assert (result is not None) == pair_sync(rows)
            if result is None:
                continue
            for mask in range(1, (1 << n) - 1):
                step = extend(mask, rows, info)
                assert step is not None
                neutral += step[2]
                sets += 1
            checked += 1
    print("single-head machines, all proper sets, sets requiring a neutral escape:",
          checked, sets, neutral)
    print("n blocks arc_depth constructed_length extension_rounds neutral_escapes")
    for k, m in ((1, 4), (2, 4), (3, 4), (2, 8), (3, 10)):
        rows, perms, packets = fiber_example(k, m)
        info = prepare(rows, perms, packets)
        assert len(info[0]) == 1 << k
        assert escape(info[0][0], rows, info[0])[1]
        print(len(rows[0]), len(info[0]), info[1], *construct(rows, info))
