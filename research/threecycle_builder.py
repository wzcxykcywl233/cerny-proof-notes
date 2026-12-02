"""Construct closed reset words for the two-block, two-port or three-port model.

Blocks have labels 0,...,m-1 and an extra label m. The two input letters are
numbered by their target block. Input automata must be strongly connected.
"""

from collections import deque
from math import gcd, lcm


def compose(first, second):
    return tuple(second[x] for x in first)


def powers(perm):
    identity = tuple(range(len(perm)))
    result = [identity]
    current = perm
    while current != identity:
        result.append(current)
        current = compose(current, perm)
    return result


def inverse(perm):
    result = [0] * len(perm)
    for x, y in enumerate(perm):
        result[y] = x
    return tuple(result)


def cycles(perm):
    seen = set()
    result = []
    for x in range(len(perm)):
        if x in seen:
            continue
        orbit = []
        while x not in seen:
            orbit.append(x)
            seen.add(x)
            x = perm[x]
        result.append(tuple(orbit))
    return result


def fits_connected_model(cross, local, m):
    width = m + 1
    if len(cross) != 2 or len(local) != 2:
        return False
    for f, t in zip(cross, local):
        if len(f) != width or set(f) != set(range(m)) or sorted(t) != list(range(width)):
            return False
        moved = [i for i in range(width) if t[i] != i]
        if len(moved) not in (2, 3) or m not in moved:
            return False
    edges = [[] for _ in range(2 * width)]
    back = [[] for _ in edges]
    for i in (0, 1):
        for x in range(width):
            source = width * i + x
            dests = [width * i + local[i][x], width * (1 - i) + cross[i][x]]
            edges[source].extend(dests)
            for y in dests:
                back[y].append(source)
    for graph in (edges, back):
        seen = {0}
        todo = [0]
        while todo:
            for y in graph[todo.pop()]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        if len(seen) != len(graph):
            return False
    return True


def prepare(cross, local, home):
    order = (home, 1 - home)
    m = len(cross[0]) - 1
    ordinary = tuple(range(m))
    half = []
    ports = []
    bases = []
    partners = []
    for i in order:
        full = [compose(t, cross[i]) for t in powers(local[i])]
        half.append([f[:m] for f in full])
        ports.append([x for x in ordinary if local[i][x] != x])
        normalized = next((f for f in full if len(set(f[:m])) == m), None)
        if normalized is None:
            raise ValueError("No local power repairs the crossing to a bijection")
        base = normalized[:m]
        bases.append(base)
        partners.append(base.index(normalized[m]))

    bare = compose(*bases)
    owner = {x: k for k, orbit in enumerate(cycles(bare)) for x in orbit}
    pull = inverse(bases[0])
    arrows = []
    for j in (0, 1):
        selected = list(ordinary)
        endpoints = ports[j]
        if len(endpoints) == 2:
            a, b = endpoints
            x, y = (a, b) if j == 0 else (pull[a], pull[b])
            old, new = owner[x], owner[y]
            if old != new:
                owner = {v: new if label == old else label for v, label in owner.items()}
                selected[a], selected[b] = b, a
        z = selected[partners[j]]
        arrows.append([(a, z) for a in endpoints if a != z])
        bases[j] = compose(selected, bases[j])

    pull = inverse(bases[0])
    edits = arrows[0] + [(pull[a], pull[b]) for a, b in arrows[1]]
    return half, compose(*bases), edits


def moving_edges(rotation, edits, period):
    steps = []
    current = list(edits)
    for _ in range(period):
        current = [(rotation[a], rotation[b]) for a, b in current]
        steps.append(current)
    return steps


def grow_plan(rotation, edits):
    rings = cycles(rotation)
    if len(rings) not in (1, 2):
        raise ValueError("The projected machine has more than two permutation orbits")
    m = len(rotation)
    if len(rings) == 1:
        phases = moving_edges(rotation, edits, m)
        marked = {0}
        additions = []
        idle = 0
        while len(marked) < m:
            pairs = phases[len(additions) % m]
            source = next((x for x, y in pairs if x not in marked and y in marked), None)
            additions.append(source)
            if source is None:
                idle += 1
                if idle == m:
                    return None
            else:
                marked.add(source)
                idle = 0
        return 0, additions
    # A full period sweeps all pairs of compatible residues on opposite rings.
    divisor = gcd(*map(len, rings))
    classes = [set(ring[i::divisor]) for ring in rings for i in range(divisor)]
    owner = {v: i for i, cls in enumerate(classes) for v in cls}
    period = lcm(*map(len, rings))
    edges = moving_edges(rotation, edits, period)
    templates = {}
    for pairs in edges:
        for index, (x, y) in enumerate(pairs):
            templates.setdefault((owner[x], owner[y]), index)

    root = 0
    start_class = owner[root]
    reached = {start_class}
    todo = deque([start_class])
    schedule = []
    while todo:
        target = todo.popleft()
        for source, dest in templates:
            if dest == target and source not in reached:
                reached.add(source)
                todo.append(source)
                schedule.append((source, target))
    if len(reached) < len(classes):
        return None
    if len(classes[start_class]) > 1:
        dest = next((j for i, j in templates if i == start_class), None)
        if dest is None:
            return None
        schedule.append((start_class, dest))

    marked = {root}
    # Each entry is the one additional label sought in moving coordinates.
    plan = []
    for source, target in schedule:
        edge_index = templates[source, target]
        for pairs in edges:
            x, y = pairs[edge_index]
            addition = x if owner[x] == source and owner[y] == target and x not in marked and y in marked else None
            if addition is not None:
                marked.add(addition)
            plan.append(addition)
        assert classes[source] <= marked
    assert len(marked) == m
    return root, plan


def build_word(cross, local, home):
    """Return a list of target-block letters, or None if no reset exists."""
    if home not in (0, 1):
        raise ValueError("home must be 0 or 1")
    m = len(cross[0]) - 1
    if not fits_connected_model(cross, local, m):
        raise ValueError("Expected a strongly connected two-block automaton in the stated model")
    halves, rotation, edits = prepare(cross, local, home)
    plan = grow_plan(rotation, edits)
    if plan is None:
        return None
    root, additions = plan
    rounds = [(i, j, compose(a, b)) for i, a in enumerate(halves[0])
              for j, b in enumerate(halves[1])]
    rounds.sort(key=lambda item: (item[0] + item[1], item[1]))
    marked = {root}
    target = {root}
    power = tuple(range(m))
    backwards = []
    for addition in additions:
        power = compose(power, rotation)
        if addition is not None:
            marked.add(addition)
        required = {q for q, moved in enumerate(power) if moved in marked}
        inside, outside, _ = next(r for r in rounds if all(r[2][q] in target for q in required))
        backwards.append((inside, outside))
        target = required
    assert len(target) == m
    other = 1 - home
    word = [other, home]  # initial round from the complete block
    for inside, outside in reversed(backwards):
        word.extend([home] * inside + [other] * (outside + 1) + [home])
    final_size, final_block, _ = replay(cross, local, home, word)
    assert final_size == 1 and final_block == home
    assert len(word) <= (2 * m + 1)**2
    return word


def replay(cross, local, home, word):
    states = set(range(len(cross[home])))
    block = home
    cost = 0
    for letter in word:
        table = local[block] if letter == block else cross[block]
        states = {table[q] for q in states}
        cost += block != home or letter != home
        block = letter
    return len(states), block, cost
