"""Replay positive point mixing for metabelian group actions. Standard library only."""
from collections import deque
from itertools import combinations, permutations, product
from math import prod


def mul(g, h):
    """Read g first, h second."""
    return tuple(h[x] for x in g)


def inv(g):
    out = [0] * len(g)
    for i, x in enumerate(g):
        out[x] = i
    return tuple(out)


def conj(g, v):
    return mul(mul(g, v), inv(g))


def positive_words(rows, identity):
    out = {identity: ()}
    queue = deque(out)
    while queue:
        w = queue.popleft()
        for i, a in enumerate(rows):
            z = mul(w, a)
            if z not in out:
                out[z] = out[w] + (i,)
                queue.append(z)
    return out


def commutator_data(rows, identity):
    seeds = {}
    for i, a in enumerate(rows):
        for j, b in enumerate(rows):
            e = mul(mul(b, a), inv(mul(a, b)))
            if e != identity:
                seeds[e] = (i, j)
    family = set(seeds)
    queue = deque(family)
    while queue:
        d = queue.popleft()
        for a in rows:
            v = conj(a, d)
            if v not in family:
                family.add(v)
                queue.append(v)
    if any(mul(u, v) != mul(v, u) for u, v in combinations(family, 2)):
        raise ValueError("The derived subgroup is nonabelian")
    return set(positive_words(tuple(family), identity)), seeds


def coset_words(rows, identity, derived, seeds):
    chosen = {identity: ()}
    base = identity
    while len(chosen) < len(derived):
        S = set(chosen)
        period = {d for d in derived if all(mul(d, u) in S for u in S)}
        H = len(period)
        candidates = [(base, ())]
        used = {base}
        found = False
        for length in range(H.bit_length()):
            nxt = []
            for g, u in candidates:
                for c, (i, j) in seeds.items():
                    d = conj(g, c)
                    if d not in period:
                        new = {s: w + u + (i, j) for s, w in chosen.items()}
                        for s, w in chosen.items():
                            new.setdefault(mul(s, d), w + u + (j, i))
                        assert len(new) >= len(chosen) + H and len(u) + 2 <= 2 * H
                        chosen, base, found = new, mul(mul(g, rows[i]), rows[j]), True
                        break
                if found:
                    break
                for i, a in enumerate(rows):
                    h = mul(g, a)
                    if h not in used:
                        used.add(h)
                        nxt.append((h, u + (i,)))
            if found:
                break
            candidates = nxt
        assert found
    assert max(map(len, chosen.values())) <= 2 * (len(derived) - 1)
    for s, w in chosen.items():
        assert read(rows, w, identity) == mul(s, base)
    return list(chosen.values())


def read(rows, word, identity):
    g = identity
    for a in word:
        g = mul(g, rows[a])
    return g


def blocks_of(derived, n):
    blocks = sorted({tuple(sorted({d[x] for d in derived})) for x in range(n)})
    where = {x: i for i, block in enumerate(blocks) for x in block}
    return blocks, where


def lift(word, spellings):
    return sum((spellings[i] for i in word), ())


def regular_quotient(rows, blocks, where):
    k = len(blocks)
    identity = tuple(range(k))
    acts = tuple(tuple(where[a[B[0]]] for B in blocks) for a in rows)
    reps = positive_words(acts, identity)
    assert len(reps) == k and len({q[0] for q in reps}) == k
    assert max(map(len, reps.values())) <= k - 1
    return acts, reps


def whole_halfregular(rows):
    n = len(rows[0])
    identity = tuple(range(n))
    derived, seeds = commutator_data(rows, identity)
    blocks, where = blocks_of(derived, n)
    assert all(len(B) == len(derived) for B in blocks)
    first = coset_words(rows, identity, derived, seeds)
    _, reps = regular_quotient(rows, blocks, where)
    return [first, list(reps.values())]


def local_mixing(rows, starts):
    n = len(rows[0])
    identity = tuple(range(n))
    derived, seeds = commutator_data(rows, identity)
    blocks, where = blocks_of(derived, n)
    if all(len(B) == len(derived) for B in blocks):
        return whole_halfregular(rows), 2 * (len(derived) - 1) + len(blocks) - 1, len(derived)
    acts, reps = regular_quotient(rows, blocks, where)
    stages = []
    occupied = set(where[x] for x in starts)
    for t in sorted(occupied):
        block = blocks[t]
        index = {x: i for i, x in enumerate(block)}
        out = {g[t]: w for g, w in reps.items()}
        back = {inv(g)[t]: w for g, w in reps.items()}
        spellings = {}
        def insert(word):
            g = read(rows, word, identity)
            restriction = tuple(index[g[x]] for x in block)
            if restriction not in spellings or len(word) < len(spellings[restriction]):
                spellings[restriction] = word
        for C in range(len(blocks)):
            insert(out[C] + back[C])
            for i, a in enumerate(acts):
                insert(out[C] + (i,) + back[a[C]])
        words = list(spellings.values())
        for choices in whole_halfregular(list(spellings)):
            stages.append([lift(w, words) for w in choices])
    stages.append(list(reps.values()))
    k, b = len(blocks), len(blocks[0])
    return stages, 2 * len(occupied) * (2 * k - 1) * (b - 1) + k - 1, len(derived)


def verify(rows, starts):
    n = len(rows[0])
    identity = tuple(range(n))
    stages, bound, size = local_mixing(rows, starts)
    length = sum(max(map(len, choices)) for choices in stages)
    assert length <= bound <= 16 * (n - 1)
    transitions = [[read(rows, w, identity) for w in choices] for choices in stages]
    denominator = prod(map(len, transitions))
    for x in starts:
        row = [int(y == x) for y in identity]
        for choices in transitions:
            nxt = [0] * n
            for g in choices:
                for y, mass in enumerate(row):
                    nxt[g[y]] += mass
            row = nxt
        assert all(mass * n == denominator for mass in row)
    return length, bound, size


def lift_lamps(k, b):
    """Regular cyclic block shifts and one lamp step generate C_b wr C_k."""
    return [tuple(((i + 1) % k) * b + j for i, j in product(range(k), range(b))),
            tuple(i * b + (j + (i == 0)) % b for i, j in product(range(k), range(b)))]


def main():
    for n in (3, 4, 5):
        identity = tuple(range(n))
        seen = {}
        for rows in combinations(permutations(identity), 2):
            if len({g[0] for g in positive_words(rows, identity)}) != n:
                continue
            try:
                length, bound, size = verify(rows, identity[:4])
            except ValueError:
                continue
            seen[size] = seen.get(size, (0, 0))
            seen[size] = (seen[size][0] + 1, max(seen[size][1], length))
        print(f"all transitive metabelian unordered distinct pairs n={n}, "
              f"|derived|:(count,max actual length) = {dict(sorted(seen.items()))}")
    for k, b in ((3, 2), (4, 3), (5, 2), (5, 3), (6, 2)):
        rows = lift_lamps(k, b)
        starts = [b * j for j in range(min(k, 4))]
        length, bound, size = verify(rows, starts)
        print(f"C{b} wr C{k}, n={k*b}, |derived|={size}, "
              f"exact endpoint-marginal word cost={length}, theorem={bound}")
    for p in (7, 13, 29, 101):
        rows = [tuple((2*i+1) % p for i in range(p)), tuple((2*i+2) % p for i in range(p))]
        length, bound, size = verify(rows, range(p))
        print(f"affine F_{p}, two genuine-slope generators, |derived|={size}, "
              f"all-point word cost={length}, theorem={bound}")


if __name__ == "__main__":
    main()
