"""Raw inverse transitions, polynomial certificates, and an independent subset BFS."""
from collections import deque
from itertools import combinations
from random import Random

PRIME = 101


def size(mask):
    return bin(mask).count("1")


def monomials(n, degree):
    return [sum(1 << p for p in layer)
            for k in range(min(n, degree) + 1) for layer in combinations(range(n), k)]


def feature(mask, terms):
    return [int(mask & term == term) for term in terms]


class Basis:
    def __init__(self):
        self.rows = {}

    def add(self, values):
        row = list(values)
        for i, value in enumerate(row):
            if not value:
                continue
            base = self.rows.get(i)
            if base is None:
                inv = pow(value, -1, PRIME)
                self.rows[i] = [x * inv % PRIME for x in row]
                return True
            for j in range(i, len(row)):
                row[j] = (row[j] - value * base[j]) % PRIME
        return False

def inverse(mask, row):
    return sum(1 << x for x, y in enumerate(row) if mask & (1 << y))


def image(mask, row):
    out = 0
    for x, y in enumerate(row):
        if mask & (1 << x):
            out |= 1 << y
    return out


def orbit_basis(rows, start, degree):
    terms = monomials(len(rows[0]), degree)
    base = Basis()
    base.add(feature(start, terms))
    witnesses = [(start, ())]
    todo = deque(witnesses)
    while todo:
        mask, word = todo.popleft()
        for a, row in enumerate(rows):
            target = inverse(mask, row)
            if base.add(feature(target, terms)):
                new = target, (a,) + word
                todo.append(new)
                witnesses.append(new)
    return witnesses


def feasible(bad, terms):
    """A separating polynomial exists iff the empty-set feature adds a dimension."""
    span = Basis()
    for mask in bad:
        span.add(feature(mask, terms))
    return span.add(feature(0, terms))


def prefix_test(rows, core, b=0, degree=2):
    n = len(rows[0])
    start = ((1 << n) - 1) ^ core
    witness = orbit_basis(rows, start, degree + b + 1)
    terms = monomials(n, degree)
    if not feasible((x for x, _ in witness if size(x) > b), terms):
        return None
    short = orbit_basis(rows, start, degree)
    for x, word in short:
        if size(x) <= b:
            out = (1 << n) - 1
            for a in word:
                out = image(out, rows[a])
            assert size(out & start) <= b and len(word) < len(short)
            return word
    raise AssertionError("no word found: check that the core contains a reset target")


def all_preimages(rows, start):
    known = {start}
    todo = deque([start])
    while todo:
        mask = todo.popleft()
        for row in rows:
            target = inverse(mask, row)
            if target not in known:
                known.add(target)
                todo.append(target)
    return known


def entry_and_reset(rows, core):
    full = (1 << len(rows[0])) - 1
    dist = {full: 0}
    todo = deque([full])
    entry = reset = None
    while todo:
        mask = todo.popleft()
        if entry is None and mask & ~core == 0:
            entry = dist[mask]
        if size(mask) == 1 and reset is None:
            reset = dist[mask]
        if entry is not None and reset is not None:
            return entry, reset
        for row in rows:
            target = image(mask, row)
            if target not in dist:
                dist[target] = dist[mask] + 1
                todo.append(target)
    raise AssertionError("synchronization failed")


def example(h, k):
    n = h + k
    points = range(n)
    return [
        [(x+1) % h if x < h else x for x in points],
        [1-x if x < 2 else x for x in points],
        [(0 if x < h//2 else 3*h//4) if x < h else x for x in points],
        [(h if x < h//2 else 3*h//4) if x < h else x for x in points],
        [h + (x-h+1) % k if x >= h else x for x in points],
        [h if x == n-1 else x for x in points],
    ], sum(1 << i for i in points if i < h//2 or i >= h)


def full_table(n):
    return [list(range(1, n)) + [0], [1, 0] + list(range(2, n)),
            [0, 0] + list(range(2, n))]


def raw_prefix_list(rows):
    terms = monomials(len(rows[0]), 2)
    d = len(terms)
    alphabet = [tuple(terms.index(image(term, row)) for term in terms) for row in rows]
    ident = tuple(range(d))
    def as_vector(mapping):
        flat = [0] * (d*d)
        for i, j in enumerate(mapping):
            flat[i*d+j] = 1
        return flat
    span = Basis()
    span.add(as_vector(ident))
    entries = [(ident, ())]
    cursor = 0
    while cursor < len(entries):
        mapping, word = entries[cursor]
        cursor += 1
        if len(word) >= d-1:
            continue
        for letter, action in enumerate(alphabet):
            after = tuple(action[j] for j in mapping)
            if span.add(as_vector(after)):
                entries.append((after, word + (letter,)))
    return terms, entries


def audit_list(rows):
    n = len(rows[0])
    terms, entries = raw_prefix_list(rows)
    d = len(terms)
    for cut in range(1, (1 << n) - 1):
        reachable = {cut: 0}
        todo = deque([cut])
        while todo:
            mask = todo.popleft()
            for row in rows:
                target = inverse(mask, row)
                if target not in reachable:
                    reachable[target] = reachable[mask]+1
                    todo.append(target)
        cut_features = feature(cut,terms)
        from_menu, from_all = Basis(), Basis()
        for depth in range(d):
            for mapping, word in entries:
                if len(word) == depth:
                    viewed = [cut_features[j] for j in mapping]
                    check = cut
                    for a in reversed(word):
                        check = inverse(check, rows[a])
                    assert viewed == feature(check,terms)
                    from_menu.add(viewed)
            for mask, distance in reachable.items():
                if distance == depth:
                    from_all.add(feature(mask,terms))
            assert len(from_menu.rows) == len(from_all.rows)
    print("One raw prefix list:", n, "states,", len(entries), "words, all cuts and depths checked")


def audit_two_sides(n):
    half = n // 2
    all_states = (1 << n) - 1
    core = (1 << half) - 1
    rows = [list(range(1, n)) + [0], list(range(n-1)) + [0]]
    start = core ^ all_states
    basis = orbit_basis(rows, start, 3)
    terms = monomials(n, 2)
    assert feasible((x for x,_ in basis if x not in (0,all_states)), terms)
    assert not feasible((x for x,_ in basis if x != 0), terms)
    short = orbit_basis(rows, start, 2)
    assert any(x in (0, all_states) for x,_ in short)
    masks = all_preimages(rows,start)
    assert len(masks) == n * (n-1) + 2
    for mask in masks:
        boundary = sum(bool(mask & (1 << i)) and not mask & (1 << ((i+1) % n))
                       for i in range(n))
        assert 1 - boundary == int(mask in (0,all_states))
    distance = {all_states: 0}
    queue = deque(distance)
    entry_len = reset_len = None
    while queue:
        mask = queue.popleft()
        if entry_len is None and (mask & core == 0 or mask & start == 0):
            entry_len = distance[mask]
        if size(mask) == 1:
            reset_len = distance[mask]
            break
        for row in rows:
            after = image(mask,row)
            if after not in distance:
                distance[after] = distance[mask] + 1
                queue.append(after)
    assert entry_len == 1 + n * (half-1)
    assert reset_len == (n-1)**2
    print("Cerny", n, "exact entry, optimum remaining:", entry_len, reset_len-entry_len)


def audit_triple_fold(n):
    points = range(n)
    rows = [[(x+2) % n for x in points],
            [((1-x if x < 2 else x)+2) % n for x in points],
            [((2 if x < 2 else x)+2) % n for x in points]]
    assert sorted(len(set(f)) for f in rows) == [n-2, n, n]
    all_states = (1 << n)-1
    for cut in range(1,all_states):
        assert len(all_preimages(rows,cut)) == (1 << n)
    mask = all_states
    for i in range(0,n-2,2):
        align = next(j for j in points if (i+2*j) % n == 0)
        for a in [0]*align + [2] + [0]*((-align-1) % n):
            mask = image(mask,rows[a])
    assert size(mask) == 1
    _, shortest = entry_and_reset(rows, all_states)
    assert shortest <= n*(n-1)//2
    print("High-rank triple fold", n, "exact reset", shortest, "all inverse cuts full")


def main():
    rng = Random(292)
    count = success = 0
    for n in (3, 4, 5, 6):
        for trial in range(10):
            rows = [list(range(1, n)) + [0],
                    [rng.randrange(n) for _ in range(n)],
                    [rng.randrange(n) for _ in range(n)]]
            core = rng.randrange(1, (1 << n) - 1)
            badsets = all_preimages(rows, ((1 << n) - 1) ^ core)
            if 0 not in badsets:
                continue
            for b in (0, 1):
                for degree in (1, 2):
                    terms = monomials(n, degree)
                    exact = feasible((s for s in badsets if size(s) > b), terms)
                    result = prefix_test(rows, core, b, degree)
                    assert exact == (result is not None)
                    count += 1
                    success += exact
    print("Full inverse-orbit comparisons:", count, "positive certificates:", success)
    for n in range(3, 8):
        rows = full_table(n)
        for b in range(n):
            orbit = all_preimages(rows, 1)
            assert len(orbit) == 1 << n
            actual = next(d for d in range(n + 1)
                          if feasible((s for s in orbit if size(s) > b), monomials(n,d)))
            assert actual == n-b
            two_sides = next(d for d in range(n + 1)
                             if feasible((s for s in orbit if b < size(s) < n-b), monomials(n,d)))
            assert two_sides == max(0, n-2*b-1)
    print("Minimum degree checked for every exception budget on full maps, r=3..7")
    for h,k in [(8,3),(8,5),(12,4),(16,3)]:
        rows,core = example(h,k)
        entry,reset = entry_and_reset(rows, core)
        assert entry == 1 + h//4 and reset == 2 + h//4 + (k-1)**2
        if h==8:
            assert prefix_test(rows, core, 0, 1) is None
            word = prefix_test(rows, core, 0, 2)
            assert word is not None
        print("h",h,"k",k,"true minimum entry and reset:",entry,reset)
    for n in (4,6,8,10):
        audit_two_sides(n)
    audit_list(full_table(4))
    audit_list([list(range(1,5))+[0], list(range(4))+[0]])
    for n in (5,7,9):
        audit_triple_fold(n)


if __name__ == "__main__":
    main()
