"""Checks the double-idempotent criterion and reconstructs one actual word."""
from collections import deque
from itertools import combinations_with_replacement, permutations


def orbit(start, rows, advance):
    paths = {start: ()}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        for index, row in enumerate(rows):
            new = advance(state, row)
            if new not in paths:
                paths[new] = paths[state] + (index,)
                queue.append(new)
    return paths


def image(mask, row):
    out = 0
    for i, j in enumerate(row):
        if mask >> i & 1:
            out |= 1 << j
    return out


def preimage(mask, row):
    return sum(1 << i for i, j in enumerate(row) if mask >> j & 1)


def size(mask):
    return bin(mask).count("1")


def solve(rows, endpoints=(0, 1, 2, 3)):
    """Returns the certified word or None, and the number of neutral folds."""
    r = len(rows[0])
    x, z, y, t = endpoints
    full = (1 << r) - 1
    assert len({x, z, y, t}) == 4
    assert len(orbit(0, rows, lambda i, a: a[i])) == r
    fold = list(range(r))
    fold[x], fold[z] = y, t
    alphabet = tuple(rows) + (tuple(fold),)
    heavy = len(rows)
    neg, pos = (1 << x) | (1 << z), (1 << y) | (1 << t)
    signed = orbit((neg, pos), rows, lambda v, a: (image(v[0], a), image(v[1], a)))
    fus1 = orbit((x, y), rows, lambda e, a: (a[e[0]], a[e[1]]))
    fus2 = orbit((z, t), rows, lambda e, a: (a[e[0]], a[e[1]]))
    adjacency = [set() for _ in range(r)]
    for i, j in list(fus1) + list(fus2):
        adjacency[i].add(j)
        adjacency[j].add(i)
    reached = {0}
    for _ in range(r):
        reached |= set().union(*(adjacency[v] for v in reached))
    source_block = orbit(neg, rows, image)
    matching = (pos in source_block and
                all(sum((pair >> i) & 1 for pair in source_block) == 1 for i in range(r)))
    if len(reached) != r or matching:
        return None, 0, len(reached) != r, matching
    kernel1, kernel2 = (1 << x) | (1 << y), (1 << z) | (1 << t)
    first_single = next(g for holes, g in source_block.items()
                        if bool(holes & kernel1) != bool(holes & kernel2))
    assert len(first_single) <= 3 * r // 2 - 1
    source = full ^ neg
    for letter in first_single + (heavy,):
        source = image(source, alphabet[letter])
    assert size(source) == r - 3 and not source & neg
    # Full orbit gives one unconditional L. A balanced cheap permutation
    # immediately improves it, even if the whole generated group is large.
    L = max(map(len, signed.values()))
    for a in rows:
        unvisited = set(range(r))
        cost = 0
        while unvisited:
            start = next(iter(unvisited))
            c, i = 0, start
            while i in unvisited:
                unvisited.remove(i)
                c |= 1 << i
                i = a[i]
            if size(c & neg) != size(c & pos):
                break
            if c & (neg | pos):
                cost += size(c) - 1
        else:
            L = min(L, cost)
    target = (1 << y) | (1 << x)
    word = (heavy,)
    neutral = 0
    while target != full:
        start_size = size(target)
        positive = [g for (n, p), g in signed.items() if size(p & target) > size(n & target)]
        if not positive:
            # The global orbit sums to zero, so all these charges must vanish.
            assert all(size(p & target) == size(n & target) for n, p in signed)
            g = next(w for (i, j), w in fus1.items() if (target >> i ^ target >> j) & 1)
            middle = (heavy,) + g
            for letter in reversed(middle):
                target = preimage(target, alphabet[letter])
            assert size(target) == start_size
            word = middle + word
            neutral += 1
            positive = [u for (n, p), u in signed.items() if size(p & target) > size(n & target)]
            assert positive
        # Entries in the orbit are inserted in nondecreasing word length.
        extend = (heavy,) + positive[0]
        for letter in reversed(extend):
            target = preimage(target, alphabet[letter])
        word = extend + word
        assert size(target) > start_size
    actual = full
    for letter in word:
        actual = image(actual, alphabet[letter])
    number_heavy = word.count(heavy)
    assert actual == 1 << y
    assert number_heavy <= 2 * r - 4
    assert len(word) - number_heavy <= (r - 2) * (L + r - 2)
    return word, neutral, False, False


def independent_sync(rows, endpoints=(0, 1, 2, 3)):
    r = len(rows[0])
    x, z, y, t = endpoints
    fold = list(range(r))
    fold[x], fold[z] = y, t
    alphabet = tuple(rows) + (tuple(fold),)
    full = (1 << r) - 1
    return any(state & (state - 1) == 0 for state in orbit(full, alphabet, image))


def exhaustive(r):
    tested = synced = disconnected = matched = neutral = 0
    for a, b in combinations_with_replacement(permutations(range(r)), 2):
        rows = (a, b)
        if len(orbit(0, rows, lambda i, m: m[i])) < r:
            continue
        word, extra, obstacle1, obstacle2 = solve(rows)
        assert (word is not None) == independent_sync(rows)
        tested += 1
        synced += word is not None
        disconnected += obstacle1
        matched += obstacle2
        neutral += int(extra > 0)
    print("degree", r, "transitive pairs", tested, "synchronizing", synced,
          "disconnected", disconnected, "matching", matched, "used neutral", neutral)


if __name__ == "__main__":
    exhaustive(4)
    exhaustive(5)
    for degree in (6, 8, 10, 16):
        cycle = tuple((x + 1) % degree for x in range(degree))
        ends = (0, 1, 3, 2)
        word, neutral, _, _ = solve((cycle,), ends)
        assert word is not None
        alternating = sum(1 << i for i in range(0, degree, 2))
        for g in range(degree):
            assert sum((alternating >> ((v + g) % degree)) & 1 for v in ends[:2]) == 1
            assert sum((alternating >> ((v + g) % degree)) & 1 for v in ends[2:]) == 1
        print("even cycle", degree, "reset letters", len(word), "folds", word.count(1),
              "neutral on chosen route", neutral, "alternating cut is silent")
