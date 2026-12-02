"""Construct and replay fibre-layer certificates on raw transition tables."""
from collections import deque
from itertools import product

from serial_prefix_menu_check import degree_two_menu, image, size


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask & (1 << i)]


def distances(targets, reverse):
    dist = {x: 0 for x in targets}
    todo = deque(dist)
    while todo:
        y = todo.popleft()
        for x in reverse[y]:
            if x not in dist:
                dist[x] = dist[y] + 1
                todo.append(x)
    return dist


def domain(rows, inner, alphabet):
    n = len(rows[0])
    reverse = [[] for _ in range(n)]
    for a in alphabet:
        assert image(inner, rows[a]) & ~inner == 0
        for x, y in enumerate(rows[a]):
            reverse[y].append(x)
    dist = distances(bits(inner), reverse)
    unsafe = distances((x for x in range(n) if x not in dist), reverse)
    outer = sum(1 << x for x in range(n) if x not in unsafe)
    return outer, dist


def layers(rows, base, singles_only=False):
    chain = []
    current = base
    while True:
        safe = tuple(a for a, row in enumerate(rows) if image(current, row) & ~current == 0)
        choices = [(a,) for a in safe]
        if not singles_only:
            choices.insert(0, safe)
        candidates = []
        for alph in choices:
            outer, dist = domain(rows, current, alph)
            candidates.append((outer, alph, dist))
        if not candidates:
            break
        outer, alph, dist = max(candidates, key=lambda choice: size(choice[0]))
        if outer == current:
            break
        chain.append((current, outer, alph, dist))
        current = outer
    return chain


def prefix_word(mask, word, rows):
    for a in word:
        mask = image(mask, rows[a])
    return mask


def absorb(rows, good, chain):
    word = []
    for inner, outer, alphabet, dist in reversed(chain):
        assert good & ~outer == 0
        p = size(outer ^ inner)
        k_start = size(good & ~inner)
        start = len(word)

        def potential(s):
            outside = bits(s & ~inner)
            k = len(outside)
            if not k:
                return 0
            return sum(p - j + 1 for j in range(1, k)) + min(dist[x] for x in outside)

        while good & ~inner:
            x = min(bits(good & ~inner), key=dist.__getitem__)
            a = next(a for a in alphabet if dist[rows[a][x]] == dist[x] - 1)
            nxt = image(good, rows[a])
            assert potential(nxt) < potential(good)
            good = nxt
            word.append(a)
        assert len(word) - start <= k_start * p - k_start * (k_start - 1) // 2
    return tuple(word)


def check_three():
    n = 3
    full = (1 << n) - 1
    maps = list(product(range(n), repeat=n))
    eligible = successes = certificates = rescued = 0
    for rows in product(maps, repeat=2):
        # Exact subset graph identifies sync and the independent rank-2 eligibility.
        visited = {full}
        todo = deque([full])
        while todo:
            s = todo.popleft()
            for f in rows:
                t = image(s, f)
                if t not in visited:
                    visited.add(t)
                    todo.append(t)
        if not any(size(s) == 1 for s in visited) or not any(size(s) == 2 for s in visited):
            continue
        eligible += 1
        menu = degree_two_menu(rows)
        cuts = {}
        fibres = {}
        for w, f in menu:
            s = image(full, f)
            if size(s) == 2:
                cuts.setdefault(s, w)
            for q in set(f):
                b = sum(1 << i for i, y in enumerate(f) if y == q)
                if 1 < size(b) < n:
                    fibres.setdefault(b, w)
        hit = False
        for b, u in fibres.items():
            chain = layers(rows, b)
            outer = chain[-1][1] if chain else b
            for s, v in cuts.items():
                good = s & outer
                if not good:
                    continue
                middle = absorb(rows, good, chain)
                assert size(prefix_word(good, middle + u, rows)) == 1
                t = prefix_word(full, v + middle + u, rows)
                errors = size(s & ~outer)
                assert size(t) <= errors + 1
                if not errors:
                    hit = True
                certificates += 1
        successes += int(hit)
        if not hit:
            macro_entries = [(w, f) for w, f in menu if 0 < len(w) <= 2]
            macro_rows = [f for _, f in macro_entries]
            for b, u in fibres.items():
                chain = layers(macro_rows, b)
                outer = chain[-1][1] if chain else b
                feasible = next(((s, v) for s, v in cuts.items() if s & ~outer == 0), None)
                if feasible is None:
                    continue
                s, v = feasible
                mid = absorb(macro_rows, s, chain)
                expanded = tuple(a for j in mid for a in macro_entries[j][0])
                assert size(prefix_word(full, v + expanded + u, rows)) == 1
                rescued += 1
                break
    print(f"three states: eligible={eligible} covered_without_exceptions={successes} "
          f"replayed_certificates={certificates} rescued_by_short_words={rescued}")


def check_many_layers(n):
    rows = []
    for i in range(1, n):
        f = list(range(n))
        f[i] = i - 1
        rows.append(f)
    rows.append([(i + 1) % n for i in range(n)])
    full = (1 << n) - 1
    chain = layers(rows, 3, singles_only=True)
    assert len(chain) == n - 2
    s = image(full, rows[0])
    w = absorb(rows, s, chain)
    assert len(w) == n - 2 and prefix_word(s, w + (0,), rows) == 1
    print(f"r={n} single-state expansions={len(chain)} middle_cost={len(w)}")


if __name__ == "__main__":
    check_three()
    for count in (5, 12, 30):
        check_many_layers(count)
