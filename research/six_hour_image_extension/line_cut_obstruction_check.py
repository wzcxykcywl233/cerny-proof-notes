"""Independent powerset BFS and state-by-state verification of the upper words."""

from collections import deque
from math import comb


def transitions(left_size, gap):
    n = left_size + gap
    fold = tuple(min(i, left_size - 1) for i in range(n))
    generators = [fold]
    for i in range(n - 1):
        swap = list(range(n))
        swap[i], swap[i + 1] = swap[i + 1], swap[i]
        generators.append(tuple(swap))
    return generators


def distance_vectors(left_size, gap):
    n = left_size + gap
    generators = transitions(left_size, gap)
    full = (1 << n) - 1
    distances = {full: 0}
    fringe = deque([full])
    while fringe:
        state = fringe.popleft()
        for table in generators:
            image = 0
            for p, target in enumerate(table):
                if state & (1 << p):
                    image |= 1 << target
            if image not in distances:
                distances[image] = distances[state] + 1
                fringe.append(image)
    target = full ^ ((1 << gap) - 1)
    size = lambda mask: bin(mask).count("1")
    all_proper_ranks = {size(state) for state in distances if state != full}
    assert all_proper_ranks == set(range(1, left_size + 1))
    assert target in distances
    return [
        min(d for state, d in distances.items()
            if state & target == state and size(state) >= left_size - budget)
        for budget in range(left_size + 1)
    ]


def witness(left_size, gap, budget):
    n = left_size + gap
    endpoint = left_size - 1
    keep = max(1, gap - budget)
    words = [0]

    def move_right(source, destination):
        # Letter j+1 swaps j and j+1.
        words.extend(range(source + 1, destination + 1))

    for lost in range(gap - keep):
        move_right(endpoint, left_size)
        move_right(endpoint - lost - 1, endpoint)
        words.append(0)
    for i in range(keep):
        source = endpoint if i == 0 else endpoint - (gap - keep) - i
        move_right(source, left_size + keep - i - 1)
    for source in reversed(range(left_size - gap)):
        move_right(source, source + gap)
    table = transitions(left_size, gap)
    image = set(range(n))
    for a in words:
        image = {table[a][p] for p in image}
    expected = set(range(gap, left_size)) | set(range(left_size, left_size + keep))
    assert image == expected, (left_size, gap, budget, image, expected)
    return words


def closed_form(left_size, gap, budget):
    keep = max(1, gap - budget)
    hole_distance = gap * left_size - comb(gap, 2)
    return 1 + hole_distance + gap - keep + comb(keep, 2)


if __name__ == "__main__":
    families = 0
    checks = 0
    for n in range(2, 14):
        for gap in range(1, n // 2 + 1):
            left_size = n - gap
            bfs = distance_vectors(left_size, gap)
            predicted = [closed_form(left_size, gap, b) for b in range(left_size + 1)]
            lengths = [len(witness(left_size, gap, b)) for b in range(left_size + 1)]
            assert bfs == predicted == lengths, (left_size, gap, bfs, predicted, lengths)
            families += 1
            checks += left_size + 1
    print(f"{families} raw automata, {checks} exact BFS values and upper words verified")
