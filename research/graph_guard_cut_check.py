"""Independent finite checks for graph_guard_cut.md. Run with python3."""

from collections import deque
from itertools import combinations


def image(states, row):
    result = 0
    while states:
        bit = states & -states
        result |= 1 << row[bit.bit_length() - 1]
        states ^= bit
    return result


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph_table(t, edges, m, permute_layers=False, extras=False):
    n = t + m
    identity = tuple(range(n))
    adjacent = [[] for _ in range(t)]
    for x, y in edges:
        adjacent[x].append(y)
        adjacent[y].append(x)
    depth = {0: 0}
    queue = deque([0])
    while queue:
        x = queue.popleft()
        for y in adjacent[x]:
            if y not in depth:
                depth[y] = depth[x] + 1
                queue.append(y)
    assert len(depth) == t
    a, h = list(identity), list(identity)
    for j in range(1, m + 1):
        z = t + j - 1
        a[z] = z - 1 if j > 1 else 0
        h[z] = min(z + 1, n - 1)
    h[0] = t
    if permute_layers:
        for k in range(1, max(depth.values()) + 1):
            layer = [x for x in range(t) if depth[x] == k]
            for i, x in enumerate(layer):
                a[x] = layer[(i + 1) % len(layer)]
                h[x] = layer[i - 1]
    rows = [tuple(a), tuple(h)]
    for x, y in edges:
        row = list(identity)
        row[x], row[y] = y, x
        rows.append(tuple(row))
    for y in adjacent[0]:
        row = list(identity)
        row[y] = 0
        rows.append(tuple(row))
    base_count = len(rows)
    if extras:
        # Badly distorts the core metric. The shortest suffix can now be cheaper.
        rows.append(tuple([t - 1] * t + list(range(t, n))))
    return rows, base_count, [depth[x] for x in range(t)]


def potential(mask, depth, m):
    if mask & (mask - 1) == 0:
        return 0
    t = len(depth)
    core = mask & ((1 << t) - 1)
    outside = mask >> t
    highest = outside.bit_length()
    if core:
        return highest + sum(depth[x] for x in vertices(core))
    lowest = (outside & -outside).bit_length()
    return min(highest, m - lowest)


def reverse_distances(rows):
    n = len(rows[0])
    total = 1 << n
    before = [[] for _ in range(total)]
    for s in range(1, total):
        for t in {image(s, row) for row in rows}:
            before[t].append(s)
    dist = [-1] * total
    seeds = [1 << x for x in range(n)]
    queue = deque(seeds)
    for s in seeds:
        dist[s] = 0
    while queue:
        s = queue.popleft()
        for prev in before[s]:
            if dist[prev] == -1:
                dist[prev] = dist[s] + 1
                queue.append(prev)
    return dist


def replay(mask, rows, word):
    for letter in word:
        mask = image(mask, rows[letter])
    return mask


def check_pair_words(t, m, rows):
    # Counts every raw word of a given length ending at each pair/singleton.
    start = 1 | 1 << (t + m - 1)
    count = {start: 1}
    for length in range(m + 1):
        for singleton in (1, 1 << (t + m - 1)):
            assert count.get(singleton, 0) == (length == m)
        if length < m:
            following = {}
            for pair, ways in count.items():
                for row in rows:
                    target = image(pair, row)
                    following[target] = following.get(target, 0) + ways
            count = following
    assert replay(start, rows, [0] * m) == 1
    assert replay(start, rows, [1] * m) == 1 << (t + m - 1)


def prefix_basis_binary(rows):
    # The handoff menu over GF(2), using integer bit vectors for matrices.
    n = len(rows[0])
    terms = [0] + [1 << x for x in range(n)]
    terms.extend((1 << x) | (1 << y) for x, y in combinations(range(n), 2))
    position = {mask: i for i, mask in enumerate(terms)}
    action = [tuple(position[image(mask, row)] for mask in terms) for row in rows]
    d = len(terms)
    pivots = {}

    def independent(mapping):
        vector = sum(1 << (i * d + j) for i, j in enumerate(mapping))
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                return True
            vector ^= pivots[pivot]
        return False

    ident = tuple(range(d))
    assert independent(ident)
    entries = [(ident, ())]
    for mapping, word in entries:
        if len(word) == d - 1:
            continue
        for a, row in enumerate(action):
            new = tuple(row[j] for j in mapping)
            if independent(new):
                entries.append((new, word + (a,)))
    return [word for _, word in entries]


def check(t, edges, m, permute=False, extras=False, menus=False):
    rows, base_count, depth = graph_table(t, edges, m, permute, extras)
    dist = reverse_distances(rows)
    n = t + m
    full = (1 << n) - 1
    core = (1 << t) - 1
    dsum = sum(depth)
    cut_a, cut_h = [replay(full, rows, [letter] * m) for letter in (0, 1)]
    assert cut_a == core
    assert cut_h == (core ^ 1) | 1 << (n - 1)
    check_pair_words(t, m, rows)
    for mask in range(1, full + 1):
        budget = potential(mask, depth, m)
        assert 0 <= dist[mask] <= budget
        if not extras:
            assert dist[mask] == budget, (n, mask, dist[mask], budget)
        if budget:
            assert any(potential(image(mask, row), depth, m) == budget - 1
                       for row in rows[:base_count])
    assert potential(cut_a, depth, m) == dsum
    assert potential(cut_h, depth, m) == m + dsum
    if not extras:
        assert dist[full] == m + dsum
        assert dist[cut_h] - dist[cut_a] == m
    else:
        assert dist[cut_a] < dsum
    menu_lengths = []
    if menus:
        orders = [list(range(len(rows))), list(reversed(range(len(rows))))]
        for order in orders:
            ordered = [rows[i] for i in order]
            words = prefix_basis_binary(ordered)
            menu_lengths.append(len(words))
            assert (order.index(0),) * m in words
            assert (order.index(1),) * m in words
            costs = []
            for word in words:
                cut = replay(full, ordered, word)
                if word and cut & (cut - 1) and cut != full:
                    costs.append(len(word) + potential(cut, depth, m))
            assert min(costs) <= m + dsum
            if not extras:
                assert min(costs) == dist[full]
    print(f"r={n} t={t} m={m} masks={full} permute={permute} extras={extras}"
          f" distance={dist[full]} cut_distances={dist[cut_a]},{dist[cut_h]}"
          f" menus={menu_lengths}")
    return full


def check_wide(t, edges, widths, menus=False, extras=False):
    m = len(widths)
    n = t + sum(widths)
    narrow, base_count, depth = graph_table(t, edges, m, permute_layers=True)
    layers = [[0]]
    first_unused = t
    for width in widths:
        layers.append(list(range(first_unused, first_unused + width)))
        first_unused += width
    rows = []
    for index, core_row in enumerate(narrow[:base_count]):
        row = list(range(n))
        row[:t] = core_row[:t]
        if index == 1:
            row[0] = layers[1][0]
        for j in range(1, m + 1):
            for z in layers[j]:
                if index == 0:
                    row[z] = layers[j - 1][0]
                if index == 1:
                    row[z] = layers[min(m, j + 1)][0]
        rows.append(tuple(row))
    rotate = list(range(n))
    for layer in layers[1:]:
        for i, z in enumerate(layer):
            rotate[z] = layer[(i + 1) % len(layer)]
    rows.append(tuple(rotate))
    base_count = len(rows)
    if extras:
        arbitrary = list(range(n))
        arbitrary[:t] = [t - 1] * t
        for layer in layers[1:]:
            for z in layer:
                arbitrary[z] = layer[-1]
        rows.append(tuple(arbitrary))

    layer_masks = [sum(1 << z for z in layer) for layer in layers]
    core = (1 << t) - 1
    full = (1 << n) - 1

    def budget(mask):
        if mask & (mask - 1) == 0:
            return 0
        jset = [j for j in range(1, m + 1) if mask & layer_masks[j]]
        if mask & core:
            return max(jset, default=0) + sum(depth[x] for x in vertices(mask & core))
        if len(jset) == 1:
            return 1
        return min(max(jset), m - min(jset))

    dsum = sum(depth)
    assert replay(full, rows, [0] * m) == core
    last = layers[m][0]
    assert replay(full, rows, [1] * m) == (core ^ 1) | (1 << last)

    # Distinct input strings are counted, including letters with equal actions.
    pair = 1 | 1 << last
    counts = {pair: 1}
    for length in range(m + 1):
        assert counts.get(1, 0) == counts.get(1 << last, 0) == (length == m)
        nxt = {}
        for s, count in counts.items():
            for row in rows:
                dst = image(s, row)
                nxt[dst] = nxt.get(dst, 0) + count
        counts = nxt

    dist = reverse_distances(rows)
    for s in range(1, full + 1):
        cost = budget(s)
        assert 0 <= dist[s] <= cost
        if not extras:
            assert dist[s] == cost, (s, dist[s], cost)
        if cost:
            assert any(budget(image(s, row)) == cost - 1 for row in rows[:base_count])
    if menus:
        for order in (list(range(len(rows))), list(reversed(range(len(rows))))):
            ordered = [rows[i] for i in order]
            ws = prefix_basis_binary(ordered)
            assert (order.index(0),) * m in ws and (order.index(1),) * m in ws
    if not extras:
        assert dist[full] == m + dsum
        assert dist[core] == dsum
        assert dist[(core ^ 1) | (1 << last)] == dsum + m
    print(f"wide r={n} widths={widths} masks={full} extras={extras}"
          f" distance={dist[full]} menus={menus}")
    return full


def check_directed():
    from random import Random

    rng = Random(239)
    tested = 0
    for t in range(3, 8):
        for m in (2, 3):
            n = t + m
            identity = list(range(n))
            a = identity[:]
            h = identity[:]
            h[0] = t
            for j in range(m):
                a[t + j] = (t + j - 1) if j else 0
                h[t + j] = min(t + j + 1, n - 1)
            for variant in range(4):
                # A sole directed cycle has no reset word on the core.
                cycle = [(i + 1) % t for i in range(t)]
                gamma = [cycle + identity[t:]]
                for _ in range(variant):
                    gamma.append([rng.randrange(t) for _ in range(t)] + identity[t:])
                rows = [a, h] + gamma
                reverse = [[] for _ in range(t)]
                for letter, row in enumerate(gamma):
                    for x in range(t):
                        reverse[row[x]].append((x, letter))
                distance = {0: 0}
                toward_root = {}
                todo = deque([0])
                while todo:
                    y = todo.popleft()
                    for x, letter in reverse[y]:
                        if x not in distance:
                            distance[x] = distance[y] + 1
                            toward_root[x] = letter
                            todo.append(x)
                assert len(distance) == t
                full, core = (1 << n) - 1, (1 << t) - 1
                word = [0] * m
                s = replay(full, rows, word)
                assert s == core
                while s & core:
                    live = list(vertices(s & core))
                    x = min(live, key=lambda v: distance[v])
                    assert distance[x] <= t - len(live)
                    while x:
                        letter = toward_root[x]
                        s = image(s, gamma[letter])
                        x = gamma[letter][x]
                        word.append(2 + letter)
                    s = image(s, h)
                    word.append(1)
                    assert len(list(vertices(s & core))) < len(live)
                word.extend([0] * m)
                assert replay(full, rows, word) == 1
                assert len(word) <= 2 * m + t + sum(distance.values())
                assert len(word) <= 2 * m + t * (t + 1) // 2
                tested += 1
    print(f"Replayed {tested} directed-core entry and suffix words.")


def graph_distances_and_counts(rows, targets):
    n = len(rows[0])
    back = [[] for _ in range(n)]
    for row in rows:
        for x, y in enumerate(row):
            back[y].append(x)
    distances = {x: 0 for x in targets}
    ways = {x: 1 for x in targets}
    todo = deque(targets)
    while todo:
        y = todo.popleft()
        for x in back[y]:
            if x not in distances:
                distances[x] = distances[y] + 1
                ways[x] = 0
                todo.append(x)
            if distances[x] == distances[y] + 1:
                ways[x] = min(2, ways[x] + ways[y])
    return distances, ways


def verify_row_criterion(rows, a_index):
    a = rows[a_index]
    n = len(a)
    full = (1 << n) - 1
    core = full
    m = 0
    while image(core, a) != core:
        core = image(core, a)
        m += 1
    t = len(list(vertices(core)))
    if not 2 <= t < n:
        return None
    outside = full ^ core
    core_points = list(vertices(core))
    depths, _ = graph_distances_and_counts([a], core_points)
    assert m == max(depths.values())
    dist, ways = graph_distances_and_counts(rows, core_points)
    if not any(depths[x] == dist[x] == m and ways[x] == 1 for x in vertices(outside)):
        return None
    gamma = [row for row in rows if not (image(outside, row) & core)]
    if not gamma:
        return None
    outer_points = list(vertices(outside))
    to_outer, _ = graph_distances_and_counts(gamma, outer_points)
    if len(to_outer) != n:
        return None
    c = len(list(vertices(replay(outside, rows, [a_index] * m))))
    s = replay(full, rows, [a_index] * m)
    assert s == core
    used = m
    while s & core:
        x = min(vertices(s & core), key=to_outer.get)
        while to_outer[x]:
            row = next(row for row in gamma if to_outer[row[x]] == to_outer[x] - 1)
            x = row[x]
            s = image(s, row)
            used += 1
    s = replay(s, rows, [a_index] * m)
    used += m
    assert len(list(vertices(s))) <= c
    return used + reverse_distances(rows)[s], 2 * m + sum(to_outer.values()) + (c - 1) * n * (n - 1) // 2, c


def check_row_criterion():
    # Incoming transient paths lead to two different fixed core points.
    # The extra row decreases the unary depth at an off-witness source.
    # The unique shortest labeled word survives from state 5.
    a = (0, 1, 2, 0, 3, 4, 1, 6)
    parking = (3, 6, 3, 3, 4, 5, 6, 7)
    off_witness = (0, 0, 0, 3, 4, 5, 6, 1)
    rows = [a, parking, off_witness]
    actual, bound, c = verify_row_criterion(rows, 0)
    assert c == 2 and 0 < actual <= bound
    assert verify_row_criterion(rows + [a], 0) is None
    # Duplicate labels correctly break unique-word certification.
    print(f"Raw-row criterion: c={c} replay plus exact tail={actual} bound={bound}")


def main():
    total = 0
    for m in (2, 3, 4, 5):
        total += check(m + 1, [(i, i + 1) for i in range(m)], m,
                       menus=(m <= 3))
    branching = [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5)]
    cyclic = [(0, 1), (0, 2), (1, 2), (1, 3), (2, 4), (3, 4), (3, 5)]
    for graph in (branching, cyclic):
        for permute in (False, True):
            for extras in (False, True):
                total += check(6, graph, 3, permute=permute, extras=extras)
    for extras in (False, True):
        total += check_wide(3, [(0, 1), (1, 2)], [2, 2], menus=True, extras=extras)
        total += check_wide(4, [(0, 1), (0, 2), (1, 3)], [2, 3, 2], extras=extras)
    check_directed()
    check_row_criterion()
    print(f"Checked {total} nonempty subsets, counting each tested table.")


if __name__ == "__main__":
    main()
