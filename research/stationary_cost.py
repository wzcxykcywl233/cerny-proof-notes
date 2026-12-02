#!/usr/bin/env python3
"""Check the stationary mass flag bound for a finite deterministic automaton.

Run the built-in examples and seeded random cross-checks:
    python3 stationary_cost.py
    python3 stationary_cost.py --max-cerny 12 --samples 40 --random-seed 20261126
    python3 stationary_cost.py --reachable --monotone

Letter probabilities are positive and rational. The default is uniform.
The optional reachable filter includes only iterated preimages of the seed.
The monotone filter further requires nondecreasing mass at each reverse step.
All arithmetic is exact. A seed
consists of a word u and a state t and starts from the set u^{-1}({t}).
The integer mass vector is the stationary distribution scaled to coprime
integers. Scaling changes no cardinality in the bound. Enumerating subsets
and searching their images are exponential and are intended for small n.
"""

import argparse
from collections import deque
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from random import Random


def stationary_weights(letters, letter_weights=None):
    """Solve for the stationary row, then clear its denominators and common gcd."""
    n = len(letters[0])
    if letter_weights is None:
        letter_weights = (1,) * len(letters)
    if len(letter_weights) != len(letters) or min(letter_weights) <= 0:
        raise ValueError("supply one positive integer weight per letter")
    total = sum(letter_weights)
    equations = []
    for target in range(n - 1):
        equations.append([
            Fraction(sum(w for w, a in zip(letter_weights, letters) if a[i] == target)
                     - total * (i == target))
            for i in range(n)
        ] + [Fraction(0)])
    equations.append([Fraction(1)] * (n + 1))  # sum(pi) = 1
    for column in range(n):
        pivot = next((r for r in range(column, n) if equations[r][column]), None)
        if pivot is None:
            raise ValueError("stationary system is singular")
        equations[column], equations[pivot] = equations[pivot], equations[column]
        row = equations[column]
        factor = row[column]
        row[:] = [x / factor for x in row]
        for i, other in enumerate(equations):
            if i != column and other[column]:
                factor = other[column]
                other[:] = [x - factor * y for x, y in zip(other, row)]
    entries = [row[-1] for row in equations]
    denominator = lcm(*(f.denominator for f in entries))
    numerators = [int(f * denominator) for f in entries]
    divisor = reduce(gcd, numerators)
    weights = tuple(x // divisor for x in numerators)
    if min(weights) <= 0:
        raise ValueError("the certificate requires a strictly positive distribution")
    pushes = [push(weights, a) for a in letters]
    assert all(sum(w * row[i] for w, row in zip(letter_weights, pushes)) == total * weights[i]
               for i in range(n))
    return weights


def push(row, a):
    """Push a row along a letter (multiplication by M_a on the right)."""
    result = [0] * len(row)
    for i, target in enumerate(a):
        result[target] += row[i]
    return tuple(result)


def add_to_basis(basis, row):
    """Insert an integer row into a rational row echelon basis if independent."""
    for pivot, old in sorted(basis.items()):
        if row[pivot]:
            row = tuple(old[pivot] * x - row[pivot] * y for x, y in zip(row, old))
            divisor = reduce(gcd, row)
            if divisor:
                row = tuple(x // divisor for x in row)
    pivot = next((i for i, x in enumerate(row) if x), None)
    if pivot is not None:
        basis[pivot] = row


def flag(letters, weights):
    """Yield bases of V_j for j=0,...,n-2, then check V_(n-1) has full rank."""
    basis = {}
    deltas = [tuple(x - y for x, y in zip(push(weights, a), weights)) for a in letters]
    for _ in range(len(weights) - 1):
        old_rows = tuple(basis.values())
        yield old_rows
        for row in deltas:
            add_to_basis(basis, row)
        for row in old_rows:
            for a in letters:
                add_to_basis(basis, push(row, a))
    if len(basis) != len(weights) - 1:
        raise ValueError("the stationary flag does not span the zero-sum hyperplane")


def subset_sums(row):
    sums = [0]
    for value in row:
        sums += [x + value for x in sums]
    return sums


def forward(mask, a):
    result = 0
    for i, target in enumerate(a):
        if mask & (1 << i):
            result |= 1 << target
    return result


def preimage(mask, a):
    return sum(1 << i for i, dest in enumerate(a) if mask & (1 << dest))


def reachable_preimages(letters, seed, masses=None):
    """If masses are provided, traverse only nondecreasing reverse edges."""
    seen = {seed}
    todo = [seed]
    while todo:
        mask = todo.pop()
        for a in letters:
            previous = preimage(mask, a)
            if previous not in seen and (masses is None or masses[previous] >= masses[mask]):
                seen.add(previous)
                todo.append(previous)
    return seen


def seed_preimage(letters, word, target):
    mask = 1 << target
    for index in reversed(word):
        mask = preimage(mask, letters[index])
    if not mask:
        raise ValueError("the seed must have a nonempty preimage")
    return mask


def certificate(letters, word, target, letter_weights=None, reachable=False, monotone=False):
    weights = stationary_weights(letters, letter_weights)
    masses = subset_sums(weights)
    full = len(masses) - 1
    seed = seed_preimage(letters, word, target)
    if monotone:
        candidates = reachable_preimages(letters, seed, masses)
    elif reachable:
        candidates = reachable_preimages(letters, seed)
    else:
        candidates = range(1, full)
    cuts = [mask for mask in candidates if 0 < mask < full and masses[mask] >= masses[seed]]
    counts = []
    for basis in flag(letters, weights):
        # It suffices to filter the previous masks because the flag is nested.
        for row in basis:
            sums = subset_sums(row)
            cuts = [mask for mask in cuts if sums[mask] == 0]
        counts.append(len({masses[mask] for mask in cuts}))
    return weights, masses[seed], counts, len(word) + sum(counts)


def reset_threshold(letters):
    """Independent forward breadth-first search on images of the full set."""
    start = (1 << len(letters[0])) - 1
    todo = deque([(start, 0)])
    seen = {start}
    while todo:
        mask, length = todo.popleft()
        if mask & (mask - 1) == 0:
            return length
        for a in letters:
            target = forward(mask, a)
            if target not in seen:
                seen.add(target)
                todo.append((target, length + 1))
    return None


def strongly_connected(letters):
    n = len(letters[0])
    forward_edges = [set(a[i] for a in letters) for i in range(n)]
    reverse_edges = [set() for _ in range(n)]
    for i, targets in enumerate(forward_edges):
        for j in targets:
            reverse_edges[j].add(i)
    for edges in (forward_edges, reverse_edges):
        seen = {0}
        todo = [0]
        while todo:
            for j in edges[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        if len(seen) < n:
            return False
    return True


def cerny(n):
    return (tuple((i + 1) % n for i in range(n)), tuple(range(n - 1)) + (0,))


def parity(n):
    assert n % 2 == 1
    return (tuple((i + 1) % n for i in range(n)), tuple(i % 2 for i in range(n)))


def check_enlarged_parity(n):
    rotation, parity_map = parity(n)
    _, unitary = cerny(n)
    letters = (rotation, parity_map, unitary)
    weights, seed_mass, counts, bound = certificate(letters, [1], 0, reachable=True)
    seed = seed_preimage(letters, [1], 0)
    orbit = reachable_preimages(letters, seed)
    masses = subset_sums(weights)
    full = (1 << n) - 1
    supersets = [mask for mask in range(1, full) if mask & seed == seed]
    distinct = {masses[mask] for mask in supersets}
    lower_bound = 2 ** ((n - 1) // 2) - 1
    assert all(mask in orbit and masses[mask] >= seed_mass for mask in supersets)
    assert len(supersets) == len(distinct) == lower_bound <= counts[0]
    shortest = reset_threshold(letters)
    assert shortest == n + 1 and shortest <= bound
    _, _, mono_counts, mono_bound = certificate(letters, [1], 0, monotone=True)
    assert shortest <= mono_bound <= bound
    rotated_seed = seed
    for _ in range(n - 1):
        rotated_seed = preimage(rotated_seed, rotation)
    monotone_orbit = reachable_preimages(letters, seed, masses)
    final_supersets = [s for s in range(1, full) if s & rotated_seed == rotated_seed]
    assert all(s in monotone_orbit for s in final_supersets)
    assert len({masses[s] for s in final_supersets}) == lower_bound <= mono_counts[0]
    print(f"enlarged parity  n={n}  mode=monotone  counts={mono_counts}  "
          f"bound={mono_bound}  shortest={shortest}")
    print(f"enlarged parity  n={n}  mode=reachable  pi={weights}  seed={seed_mass}  "
          f"counts={counts}  j=0 lower bound={lower_bound}  bound={bound}  shortest={shortest}")


def gated_monotone_word(n, letter_weights):
    """Construct the forward reset word using the nondecreasing reverse rule."""
    rotation, parity_map = parity(n)
    _, unitary = cerny(n)
    weights = stationary_weights((rotation, parity_map, unitary), letter_weights)
    masses = subset_sums(weights)
    mask = preimage(1, parity_map)
    reverse_word = ["b", "c"]
    while mask & 3 != 3:
        rotated = preimage(mask, rotation)
        if masses[rotated] >= masses[mask]:
            mask = rotated
            reverse_word.append("r")
        else:
            expanded = preimage(mask, unitary)
            assert expanded != mask and expanded == mask | (1 << (n - 1))
            assert masses[expanded] > masses[mask]
            mask = expanded
            reverse_word.append("b")
        assert len(reverse_word) < (3 * n + 3) // 2
    reverse_word.append("c")
    return "".join(reversed(reverse_word))


def check_parity_gate(n):
    """Check the 4n-state product and both parity-cylinder constructions."""
    assert n >= 3 and n % 2 == 1
    states = [(q, x, y) for q in range(n) for x in (0, 1) for y in (0, 1)]
    letters = {
        'r': {(q, x, y): ((q + 1) % n, 1 - x, 1 - y) for q, x, y in states},
        'b': {(q, x, y): (0 if q == n - 1 else q, 0, y) for q, x, y in states},
        'c': {(q, x, y): (q % 2, x, 0) for q, x, y in states},
    }

    def walk(state, word):
        for a in word:
            state = letters[a][state]
        return state

    def closure(start, successors):
        seen = {start}
        pending = [start]
        while pending:
            for target in successors(pending.pop()):
                if target not in seen:
                    seen.add(target)
                    pending.append(target)
        return seen

    for state in states:
        assert len(closure(state, lambda s: (a[s] for a in letters.values()))) == 4 * n
    assert len({walk(s, 'c' + 'r' * (n - 1) + 'b') for s in states}) == 1

    for probabilities in ((1, 1, 1), (11, 1, 9), (1, 10, 1), (13, 2, 1)):
        word = gated_monotone_word(n, probabilities)
        assert len(word) <= (3 * n + 3) // 2
        assert len({walk(s, word) for s in states}) == 1

    # These pairs stay distinct for every word over the two remaining letters.
    witnesses = {'r': (1, 0, 0), 'b': (0, 1, 0), 'c': (0, 0, 1)}
    for omitted, other in witnesses.items():
        allowed = [table for a, table in letters.items() if a != omitted]
        pairs = closure(((0, 0, 0), other), lambda p: ((a[p[0]], a[p[1]]) for a in allowed))
        assert all(left != right for left, right in pairs)

    indices = {state: i for i, state in enumerate(states)}
    tables = tuple(tuple(indices[a[s]] for s in states) for a in letters.values())
    assert reset_threshold(tables) == n + 1

    seeds = set()
    for word in ('', 'r', 'cb', 'brc', 'rbc', 'crb'):
        fibers = {}
        for s in states:
            fibers.setdefault(walk(s, word), set()).add(s)
        seeds.update(frozenset(fiber) for fiber in fibers.values())
    for seed in seeds:
        core = {q for q, x, y in seed}
        gates = {(x, y) for q, x, y in seed}
        assert len(core) < n and len(seed) == len(core) * len(gates)
        x, y = min(gates)
        for parity in (0, 1):
            j = next(j for j in range(n) if (j in core) == (parity == 0)
                     and ((j + 1) % n in core) == (parity == 1))
            # bc clears both bits. The core identity r^n sets both to one.
            # Clear the individual bits needed before the final j flips.
            gate_word = 'bc' + 'r' * n
            if x == j % 2:
                gate_word += 'b'
            if y == j % 2:
                gate_word += 'c'
            word = 'c' + gate_word + 'r' * j
            assert {s for s in states if walk(s, word) in seed} == {
                s for s in states if s[0] % 2 == parity}
    return len(seeds)


def cycle_unitary_word(letters, letter_weights=None):
    """Construct a mass-nondecreasing reset word for the cycle/rank-two/unitary class."""
    rotation, collapse, *unitaries = letters
    n = len(rotation)
    q = 0
    cycle = set()
    while q not in cycle:
        cycle.add(q)
        q = rotation[q]
    assert len(cycle) == n and q == 0
    targets = sorted(set(collapse))
    assert len(targets) == 2 and all(collapse[q] == q for q in targets)
    assert all(sum(i != j for i, j in enumerate(a)) == 1 for a in unitaries)
    weights = stationary_weights(letters, letter_weights)

    def mass(mask):
        return sum(w for i, w in enumerate(weights) if mask & (1 << i))

    target = max(targets, key=lambda p: mass(preimage(1 << p, collapse)))
    mask = preimage(1 << target, collapse)
    size = bin(mask).count('1')
    bound = 2 + n - size + (n - 1) * (max(0, n // 2 - size + 1) + 1)
    image = sum(1 << p for p in targets)
    full = (1 << n) - 1
    reverse_word = [1]
    while mask & image != image:
        rotated = preimage(mask, rotation)
        chosen, successor = 0, rotated
        if bin(mask).count('1') <= n // 2 or mass(rotated) < mass(mask):
            for idx, a in enumerate(unitaries, 2):
                expanded = preimage(mask, a)
                if expanded != mask and expanded & mask == mask:
                    chosen, successor = idx, expanded
                    break
        assert mass(successor) >= mass(mask)
        reverse_word.append(chosen)
        if len(reverse_word) > bound:
            raise ValueError('the automaton failed the synchronizing-class bound')
        mask = successor
    if mask != full:
        reverse_word.append(1)
    assert len(reverse_word) <= bound
    return tuple(reversed(reverse_word)), target, bound


def check_cycle_unitary_class(n=4):
    """Exhaust all labelled retractions of rank two and all single unitary letters."""
    from itertools import product

    rotation = tuple((i + 1) % n for i in range(n))
    full = (1 << n) - 1
    total = synchronizing = checked = longest = 0
    for p in range(n):
        for q in range(p + 1, n):
            for other_images in product((p, q), repeat=n - 2):
                other = iter(other_images)
                collapse = tuple(i if i in (p, q) else next(other) for i in range(n))
                for src in range(n):
                    for dst in range(n):
                        if src == dst:
                            continue
                        unitary = tuple(dst if i == src else i for i in range(n))
                        letters = (rotation, collapse, unitary)
                        total += 1
                        threshold = reset_threshold(letters)
                        if threshold is None:
                            continue
                        synchronizing += 1
                        for law in ((1, 1, 1), (11, 1, 9), (2, 13, 1)):
                            word, target, bound = cycle_unitary_word(letters, law)
                            assert threshold <= len(word) <= bound
                            active = full
                            for a in word:
                                active = forward(active, letters[a])
                            assert active == 1 << target
                            weights = stationary_weights(letters, law)
                            masses = subset_sums(weights)
                            mask = 1 << target
                            for a in reversed(word):
                                previous = preimage(mask, letters[a])
                                assert masses[previous] >= masses[mask]
                                mask = previous
                            assert mask == full
                            checked += 1
                            longest = max(longest, len(word))
    return total, synchronizing, checked, longest


def report_family(name, n, letters, expected_threshold, letter_weights=None, reachable=False):
    weights, seed_mass, counts, bound = certificate(letters, [1], 0, letter_weights, reachable)
    shortest = reset_threshold(letters)
    assert shortest == expected_threshold and shortest <= bound
    probability = Fraction(letter_weights[0], sum(letter_weights)) if letter_weights else Fraction(1, 2)
    mode = "reachable" if reachable else "all"
    print(f"{name:7} n={n:2}  mode={mode}  p(rotation)={probability}  pi={weights}  seed={seed_mass}  "
          f"counts={counts}  bound={bound}  shortest={shortest}")
    return counts, bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-cerny", type=int, default=10)
    parser.add_argument("--max-parity", type=int, default=9)
    parser.add_argument("--reachable", action="store_true",
                        help="also report reachable-only Cerny counts; parity and random checks always exercise both modes")
    parser.add_argument("--monotone", action="store_true",
                        help="add monotone-only certificates to the random cross-checks; enlarged parity always shows both")
    parser.add_argument("--samples", type=int, default=20,
                        help="number of random strongly connected synchronizing DFAs per n")
    parser.add_argument("--random-seed", type=int, default=20261126)
    args = parser.parse_args()
    for n in range(2, args.max_cerny + 1):
        counts, bound = report_family("Cerny", n, cerny(n), (n - 1) ** 2)
        assert counts == [2 * n - 4] + [2 * (n - j) - 3 for j in range(1, n - 1)]
        assert bound == (n - 1) ** 2
        if args.reachable:
            _, pruned = report_family("Cerny", n, cerny(n), (n - 1) ** 2, reachable=True)
            assert pruned == (n - 1) ** 2
    for n in range(3, args.max_parity + 1, 2):
        report_family("parity", n, parity(n), n + 1)
        for letter_weights in ((1, 1), (1, 2), (2, 1)):
            _, bound = report_family("parity", n, parity(n), n + 1, letter_weights, True)
            assert bound == n + 1
    for n in (9, 13):
        check_enlarged_parity(n)
    for n in (3, 5, 7, 9, 11):
        checked = check_parity_gate(n)
        print(f'gated parity  states={4*n}  shortest={n+1}  two-letter deletions=3  monotone laws=4  checked seeds={checked}')
    total, sync, checked, longest = check_cycle_unitary_class()
    print(f'cycle/rank-two/unitary  n=4  tables={total}  synchronizing={sync}  checked paths={checked}  longest={longest}')
    random = Random(args.random_seed)
    for n in range(2, 8):
        checked = 0
        largest_gap = 0
        while checked < args.samples:
            letters = tuple(tuple(random.randrange(n) for _ in range(n)) for _ in range(2))
            if not strongly_connected(letters):
                continue
            shortest = reset_threshold(letters)
            if shortest is None:
                continue
            # Check one strongest singleton seed and one reproducible multiletter seed.
            weights = stationary_weights(letters)
            _, a, target = max((push(weights, letter)[t], i, t)
                                  for i, letter in enumerate(letters) for t in range(n))
            word = [random.randrange(2) for _ in range(3)]
            endpoint = 0
            for index in word:
                endpoint = letters[index][endpoint]
            for seed_word, state in (([a], target), (word, endpoint)):
                _, _, _, bound = certificate(letters, seed_word, state)
                _, _, _, pruned = certificate(letters, seed_word, state, reachable=True)
                assert shortest <= pruned <= bound, (letters, seed_word, state, shortest, pruned, bound)
                if args.monotone:
                    _, _, _, mono = certificate(letters, seed_word, state, monotone=True)
                    assert shortest <= mono <= pruned, (letters, seed_word, state, shortest, mono, pruned)
                largest_gap = max(largest_gap, bound - shortest)
            checked += 1
        print(f"random  n={n:2}  automata={checked}  checked seeds={2 * checked}  "
              f"max(bound-shortest)={largest_gap}")


if __name__ == "__main__":
    main()
