"""Replay an explicit nine-state table in the nontransitive four-class branch."""
from collections import deque
from itertools import combinations, product

F = (1, 0, 3, 4, 2, 1, 0, 3, 3)
A = (5, 1, 7, 3, 4, 6, 2, 8, 0)
LETTERS = (F, A)
Q = frozenset(range(9))
S = frozenset(range(5))


def image(states, word):
    result = frozenset(states)
    for row in word:
        result = frozenset(row[i] for i in result)
    return result


def distances(start, letters):
    distance = {start: 0}
    queue = deque([start])
    while queue:
        states = queue.popleft()
        for row in letters:
            target = image(states, (row,))
            if target not in distance:
                distance[target] = distance[states] + 1
                queue.append(target)
    return distance


def merge_time(states):
    return min(d for target, d in distances(frozenset(states), LETTERS).items()
               if len(target) == 1)


def main():
    assert image(Q, (F,)) == S
    for i in Q:
        assert len(distances(frozenset({i}), LETTERS)) == len(Q)
    menus = []
    for length in range(3):
        menus.append({tuple(next(iter(image({i}, mid + (F,)))) for i in range(5))
                      for mid in product(LETTERS, repeat=length)})
    assert all(len(set(row)) == 5 for rows in menus[:2] for row in rows)
    short = set.union(*menus)
    reached = distances(S, short)
    assert min(map(len, reached)) == 4
    assert {S - target for target in reached if len(target) == 4} == {
        frozenset({0}), frozenset({1})}
    blocks = [frozenset({0, 1}), frozenset({2}), frozenset({3}), frozenset({4})]
    for row in short:
        quotient = [next(j for j, b in enumerate(blocks) if image(c, (row,)) <= b)
                    for c in blocks]
        assert set(quotient) == set(range(4)) and quotient[0] == 0
    lengths = [merge_time(pair) for pair in combinations(Q, 2)]
    counts = [sum(t <= d for t in lengths) for d in range(1, 6)]
    print('cheap returns by exact middle length:', [len(rows) for rows in menus])
    print('fast pair counts through depth five:', counts)
    print('maximum pair distance:', max(lengths), 'reset threshold:', merge_time(Q))
    assert counts[-1] >= 12


if __name__ == '__main__':
    main()
