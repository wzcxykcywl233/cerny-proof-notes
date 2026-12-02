"""Construct the single-layer routes from the proof and check them on the input DFA."""
from collections import deque
from itertools import combinations, product
from random import Random


def shortest(starts, goal, step, alphabet_size):
    parent = {s: None for s in starts}
    queue = deque(parent)
    while queue:
        state = queue.popleft()
        if goal(state):
            word = []
            while parent[state] is not None:
                state, letter = parent[state]
                word.append(letter)
            return word[::-1]
        for a in range(alphabet_size):
            next_state = step(state, a)
            if next_state not in parent:
                parent[next_state] = state, a
                queue.append(next_state)
    return None


def image(s, a):
    return frozenset(a[i] for i in s)


def replay(s, word, letters):
    for a in word:
        s = image(s, letters[a])
    return s


def components(q, order):
    remaining = set(q)
    blocks = []
    while remaining:
        block = {remaining.pop()}
        previous_size = 0
        while len(block) != previous_size:
            previous_size = len(block)
            for x, y in order:
                if x in q and y in q and (x in block or y in block):
                    block.update((x, y))
        remaining -= block
        blocks.append(frozenset(block))
    return blocks


def graph_closure(seed, order):
    current = set(seed)
    previous_size = -1
    while previous_size != len(current):
        previous_size = len(current)
        current.update(y for x, y in order if x in current)
    return current


def layer_check(order, letters, signs, stats):
    n = len(letters[0])
    full = frozenset(range(n))
    blocks = components(full, order)
    index = {x: i for i, b in enumerate(blocks) for x in b}
    k_letters = len(letters)
    transition = lambda s, a: image(s, letters[a])
    reset = shortest([full], lambda s: len(s) == 1, transition, k_letters)
    if reset is None:
        return
    b = graph_closure(replay(full, reset, letters),
                      [(x, row[x]) for row in letters for x in full])
    hull = frozenset(y for y in full if
                     any(x == y or (x, y) in order for x in b)
                     and any(y == z or (y, z) in order for z in b))
    hull_blocks = components(hull, order)
    target_blocks = {index[x] for x in hull}
    inside = frozenset(x for x in full if index[x] in target_blocks)
    goals = {(x, 1) for x in hull if not any((x, y) in order for y in hull)}
    goals.update((x, -1) for x in hull if not any((y, x) in order for y in hull))
    assert all(image(hull, a) <= hull and image(inside, a) <= inside for a in letters)
    assert all(x in b for x, sign in goals)
    for i, source in enumerate(blocks):
        def block_step(block_id, a):
            return index[letters[a][next(iter(blocks[block_id]))]]
        phase1 = shortest([i], lambda j: j in target_blocks or len(blocks[j]) == 1,
                          block_step, k_letters)
        active = replay(source, phase1, letters)
        word = list(phase1)
        if len(active) > 1:
            representatives = inside
            while representatives - hull:
                path = shortest(representatives-hull, lambda x: x in hull,
                                lambda x, a: letters[a][x], k_letters)
                old_count = len(representatives - hull)
                representatives = replay(representatives, path, letters)
                assert len(representatives - hull) < old_count
                word.extend(path)
            active = replay(source, word, letters)
            representatives = next(c for c in hull_blocks if active <= c)
            while len(representatives) > 1:
                starts = set()
                for x, y in order:
                    if x in representatives and y in representatives:
                        starts.update(((x, 1), (y, -1)))
                path = shortest(starts, goals.__contains__,
                                lambda state, a: (letters[a][state[0]], (signs[a] if isinstance(signs[a], int) else signs[a][index[state[0]]])*state[1]),
                                k_letters)
                assert path is not None
                limit = 2*(len(hull)-len(hull_blocks)+1-len(representatives))+1
                assert len(path) <= limit
                k = len(representatives)
                for a in path:
                    word.append(a)
                    representatives = image(representatives, letters[a])
                    if len(representatives) < k:
                        break
                assert len(representatives) < k
                stats['signed segments'] += 1
        assert len(replay(source, word, letters)) == 1
        assert len(word) <= (n-len(blocks))**2
        stats['constructed component words'] += 1
    stats['synchronizing tables'] += 1
    stats['proper hulls'] += int(hull != full)


def admissible_maps(n, order):
    output = []
    for row in product(range(n), repeat=n):
        for sign in (1, -1):
            directed = [(row[x], row[y]) if sign == 1 else (row[y], row[x])
                        for x, y in order]
            if all(x == y or (x, y) in order for x, y in directed):
                output.append((row, sign))
                break
    return output


def seed_layer(n, letters, signs, seed):
    edges = {seed}
    queue = deque(edges)
    while queue:
        x, y = queue.popleft()
        for a, sign in zip(letters, signs):
            u, v = a[x], a[y]
            if sign == -1:
                u, v = v, u
            if u != v and (u, v) not in edges:
                edges.add((u, v))
                queue.append((u, v))
    successors = {x: graph_closure([x], edges) for x in range(n)}
    if any(x in successors[y] for x, y in edges):
        return None
    return {(x, y) for x in range(n) for y in successors[x] if x != y}


if __name__ == '__main__':
    rng = Random(1731)
    stats = dict.fromkeys(('constructed component words', 'signed segments',
                           'synchronizing tables', 'proper hulls'), 0)
    shapes = [
        (3, {(0, 2), (1, 2)}),
        (4, {(0, 1), (1, 2), (0, 2)}),
        (4, {(0, 2), (0, 3), (1, 2), (1, 3)}),
        (5, {(0, 1), (2, 1), (2, 3), (4, 3)}),
        (6, {(0, 1), (2, 1), (2, 3), (4, 5)})]
    for n, order in shapes:
        choices = admissible_maps(n, order)
        pairs = (combinations(choices, 2) if n <= 4 else
                 (rng.sample(choices, 2) for _ in range(2000)))
        for first, second in pairs:
            letters, signs = zip(first, second)
            layer_check(order, letters, signs, stats)
    print(stats)
    for dim in (2, 3):
        n = 2**dim
        flips = [tuple(x ^ (1 << i) for x in range(n)) for i in range(dim)]
        writes = [tuple(x & ~(1 << i) for x in range(n)) for i in range(dim)]
        tested = 0
        for signs in product((1, -1), repeat=2*dim):
            for x, y in combinations(range(n), 2):
                edges = seed_layer(n, flips+writes, signs, (x, y))
                if edges:
                    directions = {u ^ v for u, v in edges}
                    assert len(directions) == 1
                    step = next(iter(directions))
                    assert step and step & (step-1) == 0
                    assert len(components(range(n), edges)) == n // 2
                    tested += 1
        print('cube dimension', dim, 'nontrivial sign/seed certificates', tested)
        shears = [tuple(x ^ ((x >> 1) & (1 << i)) for x in range(n))
                  for i in range(dim-1)]
        for signs in product((1, -1), repeat=2*dim):
            for x, y in combinations(range(n), 2):
                edges = seed_layer(n, flips+writes, signs, (x, y))
                if edges is None:
                    continue
                for extra in product((1, -1), repeat=len(shears)):
                    assert seed_layer(n, flips+writes+shears, signs+extra, (x, y)) is None
        axis_order = {(i, i+1) for i in range(0, n, 2)}
        blocks = components(range(n), axis_order)
        local_signs = []
        for letter in flips+writes+shears:
            local_signs.append([1 if letter[min(block)] <= letter[max(block)] else -1
                                for block in blocks])
        layer_check(axis_order, flips+writes+shears, local_signs, stats)
        print('triangular cube', dim, 'no global first layer, local route replayed')

