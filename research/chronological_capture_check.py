"""Exact forward rank certificate from one-particle transitions."""
from collections import deque
from fractions import Fraction
from itertools import product


def image(states, row):
    return frozenset(row[x] for x in states)


def build_table(n, c):
    rows = {name: [] for name in ("L0", "L1", "R0", "R1", "d", "e", "k")}
    for x, phase in product(range(n), range(c)):
        for name, row in rows.items():
            y = x
            step = 1
            if name in ("L0", "L1") and x > 0 and int(name[1]) == x % 2:
                y -= 1
            if name in ("R0", "R1") and x + 1 < n and int(name[1]) == x % 2:
                y += 1
            if (x, phase) == (0, 0):
                if name == "e":
                    step = 2
                if name == "k":
                    y = 1
            row.append(c * y + (phase + step) % c)
    return rows


def replay(rows, states, word):
    for name in word:
        states = image(states, rows[name])
    return states


def merge_pair(rows, x, y):
    start = tuple(sorted((x, y)))
    previous = {start: None}
    queue = deque([start])
    while queue:
        pair = queue.popleft()
        if pair[0] == pair[1]:
            word = []
            while previous[pair] is not None:
                pair, name = previous[pair]
                word.append(name)
            return word[::-1]
        for name, row in rows.items():
            child = tuple(sorted((row[pair[0]], row[pair[1]])))
            if child not in previous:
                previous[child] = pair, name
                queue.append(child)
    raise AssertionError("nonmergeable pair")


def verify(n, c):
    rows = build_table(n, c)
    weights = {"L0": 3, "L1": 3, "R0": 1, "R1": 1}
    total = sum(weights.values())
    r = n * c
    all_points = frozenset(range(r))
    anchors = frozenset(range(c))
    emissions = [0] * r
    for name, weight in weights.items():
        for y in image(anchors, rows[name]):
            emissions[y] += weight

    # At depth j the vector stores 8^j K^j 1. The offset is
    # 8^j times the sum of the expected surviving emissions over these j steps.
    vectors = [[1] * r]
    offsets = [0]
    denominator = 1
    while sum(vectors[-1]) > denominator:
        last = vectors[-1]
        vectors.append([
            0 if x in anchors else sum(w * last[rows[a][x]] for a, w in weights.items())
            for x in range(r)
        ])
        offsets.append(total * offsets[-1] + sum(m * q for m, q in zip(emissions, last)))
        denominator *= total
    h = len(vectors) - 1
    bound = Fraction(sum(vectors[h]) + offsets[h], denominator)
    inverse_mass = sum(Fraction(c, 3 ** x) for x in range(n))
    assert bound <= inverse_mass + 1
    assert sum(vectors[h]) <= denominator * c * (2 ** n - 1) * Fraction(15, 16) ** h

    states = all_points
    word = []
    for j in range(h, 0, -1):
        previous = sum(vectors[j][x] for x in states) + offsets[j]
        destinations = {a: image(states, rows[a]) for a in weights}
        costs = {a: sum(vectors[j-1][x] for x in target) + offsets[j-1]
                 for a, target in destinations.items()}
        assert sum(weights[a] * costs[a] for a in costs) <= previous
        name = min(costs, key=lambda a: (costs[a], len(destinations[a]), a))
        states = destinations[name]
        word.append(name)
    prefix_rank = len(states)
    assert states == replay(rows, all_points, word)
    assert prefix_rank <= bound
    tail = []
    while len(states) > 1:
        x, y = sorted(states)[:2]
        segment = merge_pair(rows, x, y)
        assert len(segment) <= r * (r - 1) // 2
        states = replay(rows, states, segment)
        tail.extend(segment)
    assert len(replay(rows, all_points, word + tail)) == 1

    # At short horizons the inequality can be compared to *every* actual word.
    if r <= 35:
        for j in range(1, 5):
            expectation_num = 0
            for sample in product(weights, repeat=j):
                weight = 1
                for a in sample:
                    weight *= weights[a]
                expectation_num += weight * len(replay(rows, all_points, sample))
            assert expectation_num <= sum(vectors[j]) + offsets[j]
    print(f"r={r} h={h} certified_floor={bound.numerator // bound.denominator}"
          f" prefix_rank={prefix_rank} tail={len(tail)} length={h + len(tail)}")
    return word, tail


def verify_periodic_capture(p, actions_per_segment, empty_segments=0):
    from moving_phase_basin_check import rows_for

    rows = rows_for(p)
    full = range(2 * p + 1)
    period = ["a"] * (p - 2) + ["F"]
    segments = [period[i:i + actions_per_segment]
                for i in range(0, len(period), actions_per_segment)] + [[]] * empty_segments
    current = frozenset((4, 5))
    controls = []
    for segment in segments:
        row = [next(iter(replay(rows, (x,), segment))) for x in full]
        target = image(current, row)
        entrance = {x for x in full if row[x] in target}
        assert current <= entrance and len(target) == 2
        controls.append((row, entrance, target))
        current = target
    assert current == {4, 5}
    masses = [1] * len(full)
    for _ in range(p - 1):
        for row, entrance, target in controls:
            new = [int(y in target) for y in full]
            for x in full:
                if x not in entrance:
                    new[row[x]] += masses[x]
            masses = new
    assert sum(masses) == 2 and masses[4] == masses[5] == 1


if __name__ == "__main__":
    for height, phases in ((7, 5), (11, 7), (17, 9)):
        verify(height, phases)
    for p in (5, 6, 9, 23, 63):
        for span in (1, 2, 3, 5, p - 1):
            for gaps in (0, 2):
                verify_periodic_capture(p, span, gaps)
    print("periodic two-point certificates: 50")
