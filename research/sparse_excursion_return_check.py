"""Compare the short repair procedure with exact shortest paths on raw subset images."""
from collections import Counter, deque
from itertools import permutations, product
from random import Random


def shortest(start, moves, accept):
    parents = {start: None}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        if accept(state):
            word = []
            while parents[state] is not None:
                state, letter = parents[state]
                word.append(letter)
            return tuple(reversed(word))
        for letter, target in moves(state):
            if target not in parents:
                parents[target] = (state, letter)
                queue.append(target)
    return None


def follow(state, word, step):
    for letter in word:
        state = step(state, letter)
    return state


def check_case(controls, m, raw_outputs, labels=None):
    r = len(controls[0])
    n = r - m
    inner = frozenset(range(m))
    letters = range(len(controls))
    labels = tuple(range(m)) if labels is None else labels
    faults = [i for i in inner if raw_outputs[i] != labels[i]]
    assert len(faults) <= 2
    for i in inner:
        if len(faults) == 2:
            break
        if i not in faults:
            faults.append(i)

    def moves(step):
        return lambda state: ((a, step(state, a)) for a in letters)

    def point(z, a):
        return controls[a][z]

    def subset(states, a):
        return frozenset(point(z, a) for z in states)

    def pair(state, a):
        return tuple(point(z, a) for z in state)

    def drain(states, entrance=False):
        states = frozenset(states)
        word = ()
        while states - inner:
            paths = [shortest(z, moves(point), inner.__contains__) for z in states - inner]
            if None in paths:
                raise ValueError("control graph has exterior states which cannot enter")
            part = min(paths, key=len)
            if entrance:
                assert len(part) <= n - len(states - inner) + 1
            states = follow(states, part, subset)
            word += part
        return word

    entrance = drain(range(r), entrance=True)
    assert follow(frozenset(range(r)), entrance, subset) == inner
    assert len(entrance) <= n * (n + 1) // 2
    normal = frozenset(labels[i] for i in inner if i not in faults)
    holes = sorted(inner - normal)
    exc = tuple(raw_outputs[i] for i in faults)
    image = frozenset(raw_outputs)
    exact = shortest(image, moves(subset), lambda s: s <= inner and len(s) < m)
    if len(image) < m:
        repair = drain(image)
        branch = "collision"
    else:
        compatible = {}
        for z in range(r):
            compatible[z] = frozenset(t for t in inner if shortest(
                (z, t), moves(pair), lambda p: p[0] == p[1] and p[0] in inner) is not None)
        choices = [(z, t) for z in exc for t in compatible[z] & normal]
        if choices:
            prefix = min((shortest(p, moves(pair), lambda s: s[0] == s[1] and s[0] in inner)
                          for p in choices), key=len)
            assert len(prefix) <= 3 * n
            repair = prefix + drain(follow(image, prefix, subset))
            assert len(repair) <= 4 * n
            branch = "normal"
        else:
            def observation(z, mark):
                if mark not in compatible[z]:
                    return False
                if len(compatible[z]) == 1:
                    return True
                assert len(compatible[z]) == 2
                return (z, mark)

            def step(marked, a):
                if isinstance(marked, bool):
                    return marked
                z, mark = marked
                return observation(point(z, a), point(mark, a))

            def joint(states, a):
                return tuple(step(state, a) for state in states)

            def output(state):
                return state if isinstance(state, bool) else None

            initial = tuple(observation(z, mark) for z, mark in zip(exc, holes))
            prefix = shortest(initial, moves(joint),
                              lambda s: output(s[0]) != output(s[1]))
            repair = None
            branch = "equivalent"
            if prefix is not None:
                assert len(prefix) <= 2 * n + 1
                states = follow(initial, prefix, joint)
                branch = "opposite"
                for idx, state in enumerate(states):
                    if output(state) is None:
                        target = not states[1 - idx]
                        suffix = shortest(state, moves(step), lambda s: s is target)
                        assert suffix is not None and len(suffix) <= 2 * n + 1
                        prefix += suffix
                        branch = "one_undecided"
                        break
                repair = prefix + drain(follow(image, prefix, subset))

    assert (repair is None) == (exact is None)
    if repair is not None:
        final = follow(image, repair, subset)
        assert final <= inner and len(final) < m and len(repair) <= 6 * n + 2
    return branch


def main():
    counts = Counter()
    # Exhaust all ordered pairs of control rows with a two-point permutation
    # section and one external state, then all raw outputs on the section.
    controls = [p + (out,) for p in permutations(range(2)) for out in range(3)]
    for a, b in product(controls, repeat=2):
        if a[2] == b[2] == 2:
            continue
        for outputs in product(range(3), repeat=2):
            counts[check_case((a, b), 2, outputs)] += 1
    rng = Random(38129)
    for _ in range(2200):
        m = rng.randrange(2, 8)
        n = rng.randrange(1, 6)
        r = m + n
        rows = []
        for i in range(rng.randrange(2, 5)):
            inner = list(range(m))
            rng.shuffle(inner)
            exterior = [rng.randrange(r) for j in range(n)]
            if i == 0:
                # This row guarantees the basin condition. Different exterior
                # states can still require different words for a singular return.
                exterior = [rng.randrange(m + j) for j in range(n)]
            rows.append(tuple(inner + exterior))
        baseline = tuple(rows[0][:m])
        outputs = list(baseline)
        for x in rng.sample(range(m), 2):
            outputs[x] = rng.randrange(r)
        counts[check_case(rows, m, tuple(outputs), baseline)] += 1
    # Two unresolved particles with opposite labels must exercise the
    # distinguishing-prefix plus one-particle choice branch.
    for tails in product(range(4), repeat=4):
        rows = [(0, 1) + tails[:2], (1, 0) + tails[2:]]
        if not all(shortest(z, lambda q: enumerate(row[q] for row in rows),
                            lambda q: q < 2) is not None for z in (2, 3)):
            continue
        counts[check_case(rows, 2, (2, 3))] += 1
    assert all(counts[b] for b in ("normal", "opposite", "equivalent", "one_undecided"))
    print(sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
