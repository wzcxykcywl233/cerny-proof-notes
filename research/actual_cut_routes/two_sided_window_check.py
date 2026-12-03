"""Recompute the two flags and actual earliest defects from deterministic tables."""
from collections import Counter
from fractions import Fraction
from hidden_quotient_check import table


class Basis:
    def __init__(self):
        self.pivots = {}
        self.rows = []

    def add(self, row):
        work = {i: Fraction(x) for i, x in row.items() if x}
        while work:
            j = min(work)
            if j not in self.pivots:
                gain = work[j]
                self.pivots[j] = {i: a / gain for i, a in work.items()}
                self.rows.append(dict(row))
                return True
            scale = work[j]
            for i, a in self.pivots[j].items():
                v = work.get(i, 0) - scale * a
                if v:
                    work[i] = v
                else:
                    work.pop(i, None)
        return False


def push(row, letter):
    out = Counter()
    for x, value in row.items():
        out[letter[x]] += value
    return {i: v for i, v in out.items() if v}


def minus(left, right):
    out = Counter(left)
    out.subtract(right)
    return {i: v for i, v in out.items() if v}


def pull(col, letter):
    return {i: col[y] for i, y in enumerate(letter) if y in col}


def flags(r, color, letters, blocks, D, last):
    size = len(color)
    coarse = [blocks[x] for x in color]
    block_ids = set(blocks)
    fine = {i: 1 for i in range(r)}
    rows = Basis()
    first = {}
    for i, block in enumerate(blocks):
        if block in first:
            rows.add(minus({i: 1}, {first[block]: 1}))
        else:
            first[block] = i
    levels = [len(rows.rows)]
    start = 0
    for depth in range(1, D + 1):
        end = len(rows.rows)
        if depth == 1:
            for b in letters:
                rows.add(minus(push(fine, b), fine))
        for x in rows.rows[start:end]:
            for b in letters:
                rows.add(push(x, b))
        start = end
        levels.append(len(rows.rows))
    # The pullback flag is computed independently. Its dimension minus the
    # number of blocks is precisely the rank on the kernel of the colour map.
    cols = Basis()
    for a in sorted(block_ids):
        cols.add({i: 1 for i, c in enumerate(coarse) if c == a})
    reverse = [0]
    start = 0
    for _ in range(last):
        end = len(cols.rows)
        for x in cols.rows[start:end]:
            for b in letters:
                cols.add(pull(x, b))
        start = end
        reverse.append(len(cols.rows) - len(block_ids))
    eta = size - r + 1 - D
    assert levels[0] == r - len(block_ids)
    assert all(levels[i] >= levels[i - 1] + 1 for i in range(1, D))
    assert all(reverse[j] >= reverse[j - 1] + 1 for j in range(1, min(D, last + 1)))
    assert all(levels[D - 1 - j] + reverse[j] <= size - len(block_ids)
               for j in range(min(D, last + 1)))
    windows = [j for j in range(1, min(last, D - 1))
               if levels[D-j] == levels[D-j-1]+1 and reverse[j+1] == reverse[j]+1]
    if D >= 2 * eta + 3 and last >= 2 * eta + 2:
        assert windows
    return levels, reverse, windows


def earliest(r, color, letters, blocks, include_pairs=False):
    # Histories start from either the whole multiset or two points of one block.
    full = tuple(range(r))
    mass = {full}
    seen_mass = {full}
    pairs = {tuple(sorted((i,j))) for i in range(r) for j in range(i) if blocks[i] == blocks[j]}
    seen_pairs = set(pairs)
    prior = Counter(blocks)
    for depth in range(1, len(color) - r + 2):
        nxt_mass, nxt_pairs, deviations, separated = set(), set(), set(), set()
        for state in mass:
            for b in letters:
                nxt = tuple(sorted(b[x] for x in state))
                counts = Counter(blocks[color[x]] for x in nxt)
                diff = tuple(minus(counts, prior).get(i, 0) for i in range(max(blocks) + 1))
                if any(diff):
                    deviations.add(diff)
                if nxt not in seen_mass:
                    nxt_mass.add(nxt)
        if include_pairs:
            for x, y in pairs:
                for b in letters:
                    a, c = sorted((b[x], b[y]))
                    if blocks[color[a]] != blocks[color[c]]:
                        separated.add((blocks[color[a]],blocks[color[c]]))
                    if a != c and (a,c) not in seen_pairs:
                        nxt_pairs.add((a,c))
        if deviations or separated:
            return depth, deviations, separated
        mass, pairs = nxt_mass, nxt_pairs
        seen_mass |= mass
        seen_pairs |= pairs
    raise AssertionError("no failure at a depth permitted by the flag")


def synchronized_chains(length):
    r = 4
    color = tuple(range(r)) + (0,) * length + (1,) * length
    advance = list(range(len(color)))
    fire = list(color)
    for i in (0, 1):
        base = r + i * length
        advance[i] = base
        for j in range(length - 1):
            advance[base+j] = base+j+1
        fire[base+length-1] = i+2
    controls = [tuple(i+1 if x==i else i if x==i+1 else x for x in color) for i in range(3)]
    return r, color, [color, tuple(advance), tuple(fire), *controls]


def run():
    for q, e in ((1,9),(2,13),(3,50),(4,30)):
        r, color, letters = table(q,e)
        blocks = tuple(range(r))
        d, rows, _ = earliest(r,color,letters,blocks)
        eta = e+1-d
        levels, reverse, windows = flags(r,color,letters,blocks,d,min(d-1,2*eta+3))
        assert reverse[1] == q and all(sorted(x for x in row if x) == [-1,1] for row in rows)
        print("shadow chain",len(color),"states; d",d,"eta",eta,"q_1",q,
              "one-dimensional windows",windows,"terminal primal dimension",levels[d-1])
    r, color, letters = synchronized_chains(6)
    d, rows, _ = earliest(r,color,letters,tuple(range(r)))
    assert d == 7 and (-1,-1,1,1) in rows
    flags(r,color,letters,tuple(range(r)),d,min(d-1,6))
    print("parallel chains; d",d,"eta",len(color)-r+1-d,"simultaneous actual row",sorted(rows))


if __name__ == "__main__":
    run()
