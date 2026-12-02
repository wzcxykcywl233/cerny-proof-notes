"""Check the clocked ternary Hamming construction on the actual weighted maps."""

from collections import defaultdict
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, product


def run(dimension):
    vectors = list(product(range(3), repeat=dimension))
    size = len(vectors)
    index = {v: i for i, v in enumerate(vectors)}
    period = max(3 * size, 8 * dimension + 2)
    states = size + period - 1
    basis = [index[tuple(int(i == j) for i in range(dimension))]
             for j in range(dimension)]
    plus = [[index[tuple((a + b) % 3 for a, b in zip(x, y))]
             for y in vectors] for x in vectors]
    minus = [index[tuple(-x % 3 for x in v)] for v in vectors]
    phases = [0] + list(range(size, states))
    project = list(range(size)) + [0] * (period - 1)

    # The list order is the prescribed physical price order. A missing
    # logical window in the chain-head table is an identity, hence expendable.
    moves = []
    kinds = []
    shift_by = []

    def add(mapping, kind, offset=0):
        moves.append(mapping)
        kinds.append(kind)
        shift_by.append(offset)

    add(project[:], "t")
    wait = list(range(states))
    for i, phase in enumerate(phases):
        wait[phase] = phases[(i + 1) % period]
    add(wait, "a")
    for offset in range(1, size):
        add([plus[p][offset] for p in project], "t", offset)
    for i in range(dimension):
        gate = project[:]
        gate[phases[-1]] = basis[i]
        add(gate, i)

    count = len(moves)
    assert count == 1 + size + dimension
    prices = list(range(3 * count + 1, 4 * count + 1))
    window = 4 * count + 1
    bound = window * states
    unit_gate_wait = (period - 1) * prices[1]
    prices_to_align = [0] + [prices[1 + minus[x]] for x in range(1, size)]

    def key(x, y):
        return (x, y) if x <= y else (y, x)

    # Distances to the diagonal from the original point-pair graph. Collapsing
    # all diagonal targets to themselves avoids assuming the macro cost formula.
    backward = defaultdict(list)
    for x, y in combinations(range(states), 2):
        for cost, transform in zip(prices, moves):
            backward[key(transform[x], transform[y])].append(((x, y), cost))
    distance = {(x, x): 0 for x in range(states)}
    queue = [(0, p) for p in distance]
    while queue:
        cost, p = heappop(queue)
        if distance[p] != cost:
            continue
        for q, price in backward[p]:
            new = cost + price
            if new < distance.get(q, float("inf")):
                distance[q] = new
                heappush(queue, (new, q))
    assert len(distance) == states * (states + 1) // 2

    @lru_cache(None)
    def optimal_words(p):
        x, y = p
        if x == y:
            return ((),)
        result = []
        for letter, (price, transform) in enumerate(zip(prices, moves)):
            q = key(transform[x], transform[y])
            if price + distance[q] == distance[p]:
                result.extend((letter,) + word for word in optimal_words(q))
        assert result
        return tuple(result)

    # Independent macro DP. Each chosen coordinate advances the losing endpoint
    # by one. Alignment changes the reference frame for the next move.
    @lru_cache(None)
    def macro_cost(x, y):
        if x == y:
            return 0
        candidates = []
        for i, (u, v) in enumerate(zip(vectors[x], vectors[y])):
            if u == v:
                continue
            loser, winner = (x, y) if (u + 1) % 3 == v else (y, x)
            remainder = key(basis[i], plus[winner][minus[loser]])
            candidates.append(prices_to_align[loser] + unit_gate_wait
                              + prices[1 + size + i] + macro_cost(*remainder))
        return min(candidates)

    pairs = words_checked = disjoint_checks = edge_checks = moves_checked = 0
    largest_multiplicity = 0
    for x, y in combinations(range(size), 2):
        pairs += 1
        words = optimal_words((x, y))
        assert macro_cost(x, y) == distance[x, y]
        largest_multiplicity = max(largest_multiplicity, len(words))
        disjoint = (x != 0 and y != 0 and all(a + b <= 1
                    for a, b in zip(vectors[x], vectors[y])))
        different = {i for i, (a, b) in enumerate(zip(vectors[x], vectors[y])) if a != b}
        winner = index[tuple(b if (a + 1) % 3 == b else a
                             for a, b in zip(vectors[x], vectors[y]))]
        if len(different) == 1:
            i, = different
            loser = x if (vectors[x][i] + 1) % 3 == vectors[y][i] else y
            assert distance[x, y] == (prices_to_align[loser] + unit_gate_wait
                                      + prices[1 + size + i])
            assert distance[x, y] <= bound
            edge_checks += 1
        for word in words:
            words_checked += 1
            image = list(range(size))
            shift = 0
            used = []
            for step, letter in enumerate(word):
                trans = moves[letter]
                if isinstance(kinds[letter], int) and phases[-1] in image:
                    i = kinds[letter]
                    assert i in different and i not in used
                    assert phases[-1] in (image[x], image[y])
                    used.append(i)
                image = [trans[z] for z in image]
                shift = plus[shift][shift_by[letter]]
                if step + 1 < len(word):
                    assert image[x] != image[y]
            moves_checked += len(used)
            assert set(used) == different
            normalized = [plus[project[z]][minus[shift]] for z in image]
            assert normalized[x] == normalized[y] == winner
            if disjoint:
                for z, values in enumerate(vectors):
                    if all(a + b + c <= 1
                           for a, b, c in zip(vectors[x], vectors[y], values)):
                        assert normalized[z] == z
                disjoint_checks += 1
            # For any family of pairwise disjoint nonempty 0/1 supports, a
            # canonical external guide can only disturb at most two members.
            disturbed = [z for z in range(1, size)
                         if 2 not in vectors[z] and normalized[z] != z]
            for triple in combinations(disturbed, 3):
                assert any(sum(vectors[z][i] for z in triple) > 1
                           for i in range(dimension))
    # An arbitrary raw pair can start with either clock phase. The first
    # non-wait letter brings its two states to the canonical section. Verify
    # this decomposition and the original-state count independently.
    raw_words = 0
    for x, y in combinations(range(states), 2):
        for word in optimal_words((x, y)):
            raw_words += 1
            first = next(i for i, letter in enumerate(word) if kinds[letter] != "a")
            pair = (x, y)
            for letter in word[:first + 1]:
                pair = key(*(moves[letter][z] for z in pair))
            assert max(pair) < size
            assert word[first + 1:] in optimal_words(pair)
    # Reach the checksum-zero code by legal cheap pair choices from all states.
    # In the tree forest, checksum-1 vertices feed checksum-2 vertices, which
    # feed the code. No code vertex is an internal vertex scheduled for deletion.
    code = {x for x, v in enumerate(vectors) if sum(v) % 3 == 0}
    actual = set(range(states))
    assert (0,) in optimal_words(key(phases[0], phases[1]))
    actual = {moves[0][z] for z in actual}
    assert actual == set(range(size))
    shift = total_cost = 0
    for residue in (1, 2):
        for x, v in enumerate(vectors):
            if sum(v) % 3 != residue:
                continue
            y = plus[x][basis[0]]
            p = key(plus[x][shift], plus[y][shift])
            assert set(p).issubset(actual) and distance[p] <= bound
            before_rank = len(actual)
            word = optimal_words(p)[0]
            for step, letter in enumerate(word, 1):
                actual = {moves[letter][z] for z in actual}
                shift = plus[shift][shift_by[letter]]
                assert len(actual) == before_rank - int(step == len(word))
            total_cost += distance[p]
    assert {plus[z][minus[shift]] for z in actual} == code
    code_min = min(distance[key(a, b)] for a, b in combinations(actual, 2))
    assert 2 * (unit_gate_wait + min(prices[-dimension:])) > bound
    assert code_min > bound
    # Replan on the first actual loss, even when the guide pair is still apart.
    # Enumerate every nonempty canonical image for D=2; use deterministic
    # samples, the full set and the physically obtained hard image for D=3.
    if dimension == 2:
        starts = [{x for x in range(size) if mask & (1 << x)}
                  for mask in range(1, 1 << size)]
    else:
        from random import Random
        rng = Random(20261128)
        starts = [set(range(size)), actual]
        starts.extend(set(rng.sample(range(size), rng.randrange(1, size + 1)))
                      for _ in range(120))

    hamming = {(x, y): sum(a != b for a, b in zip(vectors[x], vectors[y]))
               for x, y in combinations(range(size), 2)}
    max_cost = 0
    for start in starts:
        current = set(start)
        cost = 0
        while len(current) > 1:
            guide = min(combinations(sorted(current), 2), key=hamming.__getitem__)
            previous_rank = len(current)
            for letter in optimal_words(guide)[0]:
                cost += prices[letter]
                current = {moves[letter][z] for z in current}
                if len(current) < previous_rank:
                    break
            assert len(current) < previous_rank and max(current) < size
        assert 2 * cost < 5 * bound * size
        max_cost = max(max_cost, cost)
    print(f"D={dimension} greedy_images={len(starts)} max_route_cost={max_cost}")
    print(f"D={dimension} checksum_count={len(code)} cheap_forest_merges={size - len(code)} "
          f"forest_cost_after_projection={total_cost} min_actual_code_pair={code_min} N={bound}")
    print(f"D={dimension} T={period} r={states} m={window} "
          f"all_state_pairs={len(distance) - states} slice_pairs={pairs} "
          f"directed_edges={edge_checks} shortest_words={words_checked} "
          f"max_ties={largest_multiplicity} gates={moves_checked} "
          f"disjoint_word_checks={disjoint_checks} all_raw_shortest_words={raw_words}")


def check_symbolic_family(k, block_width):
    """Enumerate all reachable support partitions, without instantiating 3^D."""
    dimension = k * block_width
    block_mask = (1 << block_width) - 1
    initial = tuple(block_mask << (i * block_width) for i in range(k))
    examined = 0

    @lru_cache(None)
    def costs(blocks):
        nonlocal examined
        if len(blocks) == 1:
            return 0, 0
        outcomes = []
        for a, b in combinations(blocks, 2):
            examined += 1
            assert not a & b
            ab = a | b
            moves_needed = bin(ab).count("1")
            rest = tuple(z for z in blocks if z != a and z != b)
            # Two different schedules, increasing and decreasing coordinates.
            # Throughout either schedule all unselected blocks remain fixed.
            indices = [i for i in range(dimension) if ab & (1 << i)]
            for schedule in (indices, reversed(indices)):
                x, y = a, b
                for step, i in enumerate(schedule, 1):
                    if a & (1 << i):
                        y |= 1 << i
                    else:
                        x |= 1 << i
                    assert ((x == y) == (step == moves_needed))
                    assert all(x != z and y != z for z in rest)
                assert x == y == ab
            lo, hi = costs(tuple(sorted(rest + (ab,))))
            outcomes.append((lo + moves_needed, hi + moves_needed))
        return min(v[0] for v in outcomes), max(v[1] for v in outcomes)

    best, worst = costs(initial)
    rounds = (k - 1).bit_length()
    assert best <= dimension * rounds
    print(f"symbolic D={dimension} k={k} b={block_width} "
          f"partitions={costs.cache_info().currsize} merges={examined} "
          f"min_gates={best} max_gates={worst} balanced_bound={dimension * rounds}")


if __name__ == "__main__":
    run(2)
    run(3)
    check_symbolic_family(4, 2)
    check_symbolic_family(6, 3)
    check_symbolic_family(7, 4)
