"""Check the cross-block count against every coloring in four small shapes."""
from itertools import combinations, product


def minimum_cross(blocks, size):
    n = blocks * size
    cross = [(i, j) for i, j in combinations(range(n), 2) if i // size != j // size]
    smallest = len(cross)
    checked = 0
    for row in product(range(blocks), repeat=n):
        count = sum(row[i] == row[j] for i, j in cross)
        if count:
            smallest = min(smallest, count)
            checked += 1
        else:
            assert all(len(set(row[j:j+size])) == 1 for j in range(0, n, size))
            assert len(set(row)) == blocks
    return checked, smallest


if __name__ == '__main__':
    for r, s in ((2, 2), (2, 3), (3, 3), (4, 2)):
        total, minimum = minimum_cross(r, s)
        assert minimum == s
        print(r, s, total, minimum)
