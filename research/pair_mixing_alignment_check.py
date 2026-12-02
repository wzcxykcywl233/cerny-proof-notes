"""Use integer path counts for the two moments and replay every chosen control."""
from itertools import combinations, product


def mix_example(m):
    # A lazy shuffle with explicit generators; the generated group is symmetric.
    # All distinct ordered pairs form one orbit. Diagonal pairs form another.
    controls = [tuple(range(m))]
    for x, y in combinations(range(m), 2):
        row = list(range(m))
        row[x], row[y] = row[y], row[x]
        controls.append(tuple(row))
    k = len(controls)
    pairs = list(product(range(m), repeat=2))
    links = [[a[x] * m + a[y] for a in controls] for x, y in pairs]
    # Conjugation symmetry makes the rows starting at (0,0) and (0,1)
    # representative of the diagonal and off-diagonal blocks respectively.
    counts = [[int(i == start) for i in range(m * m)] for start in (0, 1)]
    power = 1
    depth = 0
    while True:
        valid = True
        for start, row in enumerate(counts):
            orbit = [i for i, (x, y) in enumerate(pairs) if (x != y) == bool(start)]
            numer = sum(abs(row[i] * len(orbit) - power) for i in orbit)
            valid &= numer * 12 * m ** 3 <= 2 * len(orbit) * power
        if valid:
            break
        counts = [[sum(row[j] for j in ns) for ns in links] for row in counts]
        power *= k
        depth += 1

    # Witness and target deliberately give a negative unaligned deviation.
    before = [0] * m
    for state in range(m):
        before[0 if state < 2 else state] += 1
    deviation = [count - 1 for count in before]
    for mask in range(1, 1 << m):
        target = [int(bool(mask & (1 << i))) for i in range(m)]
        if sum(d * bit for d, bit in zip(deviation, target)) >= 0:
            continue
        kernels = [[target[x] * target[y] for x, y in pairs]]
        for _ in range(depth):
            kernels.append([sum(kernels[-1][j] for j in ns) for ns in links])

        def score(row, remaining):
            moments = kernels[remaining]
            first = sum(row[x] * moments[x * m + x] for x in range(m))
            second = sum(row[x] * row[y] * v for (x, y), v in zip(pairs, moments))
            return second + m * first

        def push(row, generator):
            after = [0] * m
            for x, y in enumerate(generator):
                after[y] = row[x]
            return after

        row = deviation[:]
        applied = []
        assert score(row, depth) > 0
        for remaining in reversed(range(depth)):
            letter = max(range(k), key=lambda j: score(push(row, controls[j]), remaining))
            row = push(row, controls[letter])
            applied.append(letter)
        images = [0 if x < 2 else x for x in range(m)]
        for j in applied:
            images = [controls[j][x] for x in images]
        assert sum(target[x] for x in images) > sum(target)
    return depth


if __name__ == "__main__":
    print({m: mix_example(m) for m in range(3, 9)})
