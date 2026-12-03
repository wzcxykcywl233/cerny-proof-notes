"""Exact extraction and suffix replay for the balanced face of a menu of maps."""
from collections import deque
from fractions import Fraction
from itertools import product
from random import Random


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def gram_coordinates(cols, target):
    """Least squares on independent rational columns, with exact arithmetic."""
    if not cols:
        return []
    rows = [[Fraction(dot(a, b)) for b in cols] + [Fraction(dot(a, target))] for a in cols]
    for i in range(len(cols)):
        # Positive definite leading minors permit unpivoted elimination.
        pivot = rows[i][i]
        assert pivot
        rows[i] = [v / pivot for v in rows[i]]
        for j in range(len(cols)):
            if j != i and rows[j][i]:
                rows[j] = [a - rows[j][i] * b for a, b in zip(rows[j], rows[i])]
    return [row[-1] for row in rows]


def cone_projection(cols, target):
    """Exact nonnegative least squares. Return a primal representation and polar residual."""
    active, mass = [], []
    while True:
        residual = tuple(t - sum(m * cols[j][i] for j, m in zip(active, mass)) for i, t in enumerate(target))
        correlations = [dot(c, residual) for c in cols]
        entering = max(range(len(cols)), key=correlations.__getitem__)
        if correlations[entering] <= 0:
            assert all(dot(cols[j], residual) == 0 for j in active)
            return dict(zip(active, mass)), residual
        active.append(entering)
        mass.append(Fraction(0))
        while True:
            changed = gram_coordinates([cols[j] for j in active], target)
            if min(changed) > 0:
                mass = changed
                break
            fraction = min(x / (x - y) for x, y in zip(mass, changed) if y <= 0 and x > y)
            mass = [x + fraction * (y - x) for x, y in zip(mass, changed)]
            assert min(mass) == 0
            alive = [(j, m) for j, m in zip(active, mass) if m]
            active, mass = [j for j, m in alive], [m for j, m in alive]


def face(cols):
    """Both certificates are verified: a positive balance and one exposing functional."""
    cols = list(dict.fromkeys(cols))
    assert cols
    positive = [Fraction(0)] * len(cols)
    polar = [Fraction(0)] * len(cols[0])
    for j, vector in enumerate(cols):
        if positive[j] or dot(vector, polar) < 0:
            continue
        support, residual = cone_projection(cols, [-x for x in vector])
        if any(residual):
            assert dot(vector, residual) < 0
            polar = [x + y for x, y in zip(polar, residual)]
        else:
            positive[j] += 1
            for i, amount in support.items():
                positive[i] += amount
    for j, vector in enumerate(cols):
        assert bool(positive[j]) == (dot(vector, polar) == 0)
        assert dot(vector, polar) <= 0
    assert all(sum(c[i] * m for c, m in zip(cols, positive)) == 0 for i in range(len(polar)))
    return {c for c, m in zip(cols, positive) if m}


def push(counts, mapping):
    out = [0] * len(mapping)
    for x, y in enumerate(mapping):
        out[y] += counts[x]
    return tuple(out)


def compose(first, second):
    return tuple(second[i] for i in first)


def adjoin(row, echelon):
    row = list(map(Fraction, row))
    for i in sorted(echelon):
        if row[i]:
            row = [x - row[i] * y for x, y in zip(row, echelon[i])]
    for i, pivot in enumerate(row):
        if pivot:
            echelon[i] = [v / pivot for v in row]
            return True
    return False


def actual_basis(menu, s):
    """Independent orbit rows including the actual generating words."""
    echelon, basis, todo = {}, [], deque()
    adjoin(s, echelon)
    basis.append((s, ()))
    todo.append((s, ()))
    while todo:
        row, word = todo.popleft()
        for i, mapping in enumerate(menu):
            nxt = push(row, mapping)
            if adjoin(nxt, echelon):
                entry = (nxt, word + (i,))
                basis.append(entry)
                todo.append(entry)
    return basis


def evaluate(word, menu, r):
    current = tuple(range(r))
    for i in word:
        current = compose(current, menu[i])
    return current


def compress(menu):
    r = len(menu[0])
    identity, s = tuple(range(r)), (1,) * r
    options = list(dict.fromkeys([identity] + list(menu)))
    defects = [sub(push(s, row), s) for row in options]
    balanced = face(defects)
    core = [row for row, defect in zip(options, defects) if defect in balanced]
    start = {}
    for d in balanced:
        adjoin(d, start)
    k = r - len(start)
    basis = actual_basis(core, s)
    kp = r + 1 - len(basis)
    horizon = max(len(w) for _, w in basis)
    assert horizon <= 1 + k - kp
    frozen, word, mapping, stages = {}, (), identity, []
    while True:
        free = sorted(set(mapping).difference(frozen))
        if not free:
            break
        j = free[0]
        while True:
            target = tuple(int(x == j) for x in mapping)
            size = sum(target)
            assert size > 0
            witness = next((w for row, w in basis if dot(row, target) != size), None)
            if witness is None:
                frozen[j] = size
                break
            obs = target
            chosen = None
            for pos in reversed(range(len(witness))):
                gen = core[witness[pos]]
                obs2 = tuple(obs[y] for y in gen)
                if sum(obs2) != size:
                    leading = next(z for z, gen in enumerate(core) if sum(obs[y] for y in gen) > size)
                    chosen = (leading,) + witness[pos + 1:]
                    break
                obs = obs2
            assert chosen is not None
            word = chosen + word
            mapping = compose(evaluate(chosen, core, r), mapping)
            assert mapping.count(j) > size and all(mapping.count(t) == f for t, f in frozen.items())
            stages.append(len(chosen))
    m = len(frozen)
    assert sum(stages) == len(word) <= (r - m) * horizon
    assert len(stages) <= r - m and m <= kp
    assert evaluate(word, core, r) == mapping
    return k, kp, horizon, m, len(word), core, mapping


def independent_min_rank(menu, r):
    queue = deque([frozenset(range(r))])
    seen = set(queue)
    while queue:
        current = queue.popleft()
        for row in menu:
            nxt = frozenset(row[i] for i in current)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return min(map(len, seen))


def selfcheck():
    total = 0
    for r in range(1, 4):
        maps = list(product(range(r), repeat=r))
        for i, one in enumerate(maps):
            for two in maps[i:]:
                k, kp, horizon, m, price, core, image = compress([one, two])
                assert m == independent_min_rank(core, r)
                total += 1
    rng = Random(20261203)
    for r in range(4, 9):
        for _ in range(25):
            # The first pair is balanced with arbitrary coincident sources at several outputs.
            first = list(range(r)) * 2
            rng.shuffle(first)
            core1, core2 = tuple(first[:r]), tuple(first[r:])
            rest = [tuple(rng.randrange(r) for _ in range(r)) for _ in range(3)]
            k, kp, horizon, m, price, core, image = compress([core1, core2] + rest)
            assert m == independent_min_rank(core, r)
            total += 1
    print("exact faces, words, and independent minimum ranks:", total)


if __name__ == "__main__":
    selfcheck()
