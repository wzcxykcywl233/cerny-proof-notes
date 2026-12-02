"""Check a genuine F2 prefix-list cut and all later true drops on renamed raw rows."""
from collections import deque
from itertools import combinations, product
from random import Random

from dense_onecluster_words import raw_step


def renamed_rows(k):
    n = 2 * k
    labels = list(range(n))
    Random(100 + k).shuffle(labels)
    rows = [[0] * n for _ in range(3)]
    for a in range(3):
        for x in range(n):
            rows[a][labels[x]] = labels[(x + raw_step(k, x, a)) % n]
    return rows


def recover_coordinates(rows):
    n = len(rows[0])
    k = n // 2
    for first, second in combinations(range(len(rows)), 2):
        left, right = rows[first], rows[second]
        # Every candidate pair for this family differs in exactly four rows.
        if sum(x != y for x, y in zip(left, right)) != 4:
            continue
        options = [tuple(sorted({x, y})) for x, y in zip(left, right)]
        matchings = [f for f in product(*options) if len(set(f)) == n]
        if len(matchings) != 1:
            continue
        rotation = matchings[0]
        for a0, a1 in [(first, second), (second, first)]:
            for origin in range(n):
                if rows[a0][origin] == rotation[origin]:
                    continue
                circle = []
                x = origin
                while x not in circle:
                    circle.append(x)
                    x = rotation[x]
                if len(circle) != n:
                    continue
                slot = {x: j for j, x in enumerate(circle)}
                e = (slot[rows[a0][origin]] - slot[rotation[origin]]) % n
                ordered = [circle[(e * j) % n] for j in range(n)]
                if len(set(ordered)) != n:
                    continue
                pos = {x: j for j, x in enumerate(ordered)}
                if all(pos[rows[a][x]] == (i + 3 + int(i % k == gate)) % n
                       for gate, a in enumerate([a0, a1])
                       for i, x in enumerate(ordered)):
                    return a0, a1, pos
    raise AssertionError("The two original gate maps were not recovered")


def subset_actions(rows):
    n = len(rows[0])
    small = [()] + [(x,) for x in range(n)] + list(combinations(range(n), 2))
    index = {u: j for j, u in enumerate(small)}
    actions = [[index[tuple(sorted({row[x] for x in u}))] for u in small]
               for row in rows]
    return small, index, actions


def pair_distances(small, actions):
    rev = [[] for _ in small]
    for letter, action in enumerate(actions):
        for i, dest in enumerate(action):
            if len(small[i]) == 2:
                rev[dest].append((i, letter))
    dist = {}
    next_letter = {}
    queue = deque(i for i, u in enumerate(small) if len(u) == 1)
    for i in queue:
        dist[i] = 0
    while queue:
        i = queue.popleft()
        for parent, a in rev[i]:
            if parent not in dist:
                dist[parent] = dist[i] + 1
                next_letter[parent] = a
                queue.append(parent)
    assert len(dist) == len(small) - 1
    return dist, next_letter


def matrix_bits(columns):
    """Each matrix row has one 1. Use one Python integer for F2 elimination."""
    width = len(columns)
    packed = 0
    for col in reversed(columns):
        packed = (packed << width) | (1 << col)
    return packed


def listed_word(depth, witness, small, actions):
    basis = {}

    def keep(cols):
        v = matrix_bits(cols)
        while v:
            i = v.bit_length() - 1
            if i not in basis:
                basis[i] = v
                return True
            v ^= basis[i]
        return False

    identity = list(range(len(small)))
    assert keep(identity)
    layer = [(identity, ())]
    for t in range(1, depth + 1):
        new_layer = []
        for cols, word in layer:
            for a, action in enumerate(actions):
                after = [action[i] for i in cols]
                if keep(after):
                    w = word + (a,)
                    if len(small[after[witness]]) == 1:
                        assert t == depth
                        return w
                    new_layer.append((after, w))
        layer = new_layer
    raise AssertionError("No retained matrix has the first nonzero readout")


def shortest_arc(survivors, pos, k):
    u = sorted({pos[x] % k for x in survivors})
    if len(u) == 1:
        return u[0], 0
    # Cutting a largest circular gap leaves a shortest closed containing arc.
    gap, begin = max(((y - x) % k, y) for x, y in zip(u, u[1:] + u[:1]))
    return begin, k - gap


def check(k):
    rows = renamed_rows(k)
    a0, a1, pos = recover_coordinates(rows)
    kpair = (a0, a1)
    small, index, acts = subset_actions(rows)
    dist, pair_next = pair_distances(small, acts)
    n = 2 * k
    limit = n * (n - 1) // 2
    length = (k - 4) // 3
    witness = next(i for i in sorted(dist) if dist[i] == length)
    word = listed_word(length, witness, small, acts)
    survivors = set(range(n))
    for a in word:
        survivors = {rows[a][x] for x in survivors}
    entry_rank = len(survivors)
    assert n / 127 <= entry_rank < n

    def potential(s):
        if len(s) == 1:
            return 0
        if len(s) == 2:
            return dist[index[tuple(sorted(s))]]
        return limit + k * shortest_arc(s, pos, k)[1]

    segment_lengths = []
    initial_potential = potential(survivors)
    while len(survivors) > 1:
        before_size, before_phi = len(survivors), potential(survivors)
        count = 0
        if before_size > 2:
            begin, width = shortest_arc(survivors, pos, k)
        while len(survivors) == before_size:
            if before_size == 2:
                a = pair_next[index[tuple(sorted(survivors))]]
            else:
                assert 0 < width < k
                if begin in (0, 1):
                    gate = begin
                    begin = (begin + 4) % k
                    width -= 1
                else:
                    gate = int((begin + width) % k == 0)
                    begin = (begin + 3) % k
                a = kpair[gate]
            survivors = {rows[a][x] for x in survivors}
            if before_size > 2:
                assert all((pos[x] - begin) % k <= width for x in survivors)
            count += 1
        assert count <= k + before_phi - potential(survivors)
        segment_lengths.append(count)
    assert sum(segment_lengths) <= k * (entry_rank - 1) + initial_potential
    print("k", k, "list prefix", word, "entry rank", entry_rank,
          "suffix length", sum(segment_lengths), "true drops", len(segment_lengths))


if __name__ == "__main__":
    for parameter in [11, 14, 17, 20]:
        check(parameter)
