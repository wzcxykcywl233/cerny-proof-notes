"""Check hard-pair membership on the 126-state example using raw letters."""
from collections import defaultdict, deque
from itertools import combinations_with_replacement

from recurrent_defect_prefix_check import make_rows


def main():
    rows = make_rows(32)
    n = len(rows[0])
    assert n == 126
    assert all(len(set(row)) == 124 for row in rows)

    # Reachability from every state checks strong connectivity directly.
    for source in range(n):
        reached = {source}
        queue = deque([source])
        while queue:
            x = queue.popleft()
            for row in rows:
                y = row[x]
                if y not in reached:
                    reached.add(y)
                    queue.append(y)
        assert len(reached) == n

    predecessors = defaultdict(list)
    for pair in combinations_with_replacement(range(n), 2):
        x, y = pair
        for row in rows:
            image = tuple(sorted((row[x], row[y])))
            predecessors[image].append(pair)
    distance = {(q, q): 0 for q in range(n)}
    queue = deque(distance)
    while queue:
        target = queue.popleft()
        for pair in predecessors[target]:
            if pair not in distance:
                distance[pair] = distance[target] + 1
                queue.append(pair)
    assert len(distance) == n * (n + 1) // 2
    assert distance[33, 49] == max(distance.values()) == 543
    print("126 states, strongly connected, five rank-124 letters, maximum pair distance 543")


if __name__ == "__main__":
    main()
