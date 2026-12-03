"""Replay two real shadow lifts and certify every cut by its actual short return."""
from collections import deque
from itertools import permutations


def compose(a, b):
    return tuple(b[i] for i in a)


def shortest(rows, states):
    start = frozenset(range(states))
    queue = deque([(start, 0)])
    seen = {start}
    while queue:
        subset, length = queue.popleft()
        if len(subset) == 1:
            return length
        for row in rows:
            image = frozenset(row[i] for i in subset)
            if image not in seen:
                seen.add(image)
                queue.append((image, length + 1))
    return None


def machine(r, targets, separate):
    core = tuple(range(r))
    projected = core + (0, 1)
    shift = tuple((i + 1) % r for i in projected)
    double = targets + core[2:]
    finish = core + targets

    def prepare(active):
        return tuple(r + i if i in active else i for i in projected)

    rows = (projected, shift, prepare({0, 1}), finish)
    if separate:
        rows += (prepare({0}),)
    core_rows = (shift[:r], double)
    if separate:
        core_rows += ((targets[0],) + core[1:],)
    return rows, core_rows


def check(r, targets, separate):
    rows, core = machine(r, targets, separate)
    first = rows[0]
    assert all(len(set(compose(row[:r], first))) == r for row in rows)
    after = {
        compose(compose(row[:r], rows[3]), first) for row in rows
    }
    shifts = {tuple(row.count(i) - 1 for i in range(r)) for row in after}
    signatures = {(v[targets[0]], v[targets[1]]) for v in shifts}
    assert signatures == ({(0, 0), (1, 1), (1, 0)} if separate else {(0, 0), (1, 1)})
    raw_len = shortest(rows, r + 2)
    baseline = shortest(core, r)
    assert (raw_len is None) == (baseline is None)
    if raw_len is not None:
        assert baseline <= raw_len <= 1 + 2 * baseline
    if separate and targets == (2, 4) and r % 2 == 0:
        parity = set(range(0, r, 2))
        def delta(vector, turn, target):
            return sum(vector[(i - turn) % r] for i in target)
        pair = tuple(int(i == 2) - int(i == 0) for i in range(r))
        assert all(delta(pair, j, parity) == 0 for j in range(r))
        assert any(delta(v, j, parity) > 0 for v in shifts for j in range(r))
        for mask in range(1, (1 << r) - 1):
            target = {i for i in range(r) if mask >> i & 1}
            assert any(delta(v, j, target) > 0 for v in shifts for j in range(r))
    return raw_len, baseline


if __name__ == "__main__":
    tested = 0
    for r in range(4, 10):
        for targets in permutations(range(2, r), 2):
            for separate in (False, True):
                check(r, targets, separate)
                tested += 1
    print(tested, "physical models checked")