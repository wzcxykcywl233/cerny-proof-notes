"""Independent raw-word replay for the dense two-cycle defect-one lemma."""
from collections import Counter, deque
from math import gcd
from random import Random


def count(s):
    return bin(s).count("1")


def compose(rows):
    result = tuple(range(len(rows[0])))
    for row in rows:
        result = tuple(row[x] for x in result)
    return result


def pre(row, s):
    return sum(1 << i for i, x in enumerate(row) if (s >> x) & 1)


def rotate(s, i, p):
    i %= p
    return ((s >> i) | (s << (p-i))) & ((1 << p)-1)


class Table:
    def __init__(self, p, q, f, extra):
        self.p, self.q, self.n = p, q, p+q
        self.cm, self.um = (1 << p)-1, (1 << q)-1
        self.all = (1 << (p+q))-1
        a = tuple((i+1) % p for i in range(p)) + tuple(p+(i+1) % q for i in range(q))
        self.rows = [a, tuple(f)] + [tuple(row) for row in extra]
        assert set(f) == set(range(p+q))-{p} and f.count(0) == 2
        self.k = sum(x >= p for x in f[:p])
        self.ts = [(t, f[t % p]-p, f[p+t % q]) for t in range(p+q-1)
                   if f[t % p] >= p and 0 < f[p+t % q] < p]
        self.cross = []
        self.aux = []
        for t, x, y in self.ts:
            word = (1,) + (0,)*t + (1,)
            row = compose([self.rows[i] for i in word])
            assert sorted(row.count(i)-1 for i in range(self.n)) == [-1, -1]+[0]*(self.n-4)+[1, 1]
            assert (row.count(0), row.count(y), row.count(p+x), row.count(p)) == (2, 0, 2, 0)
            self.aux.append((row, word))
            e = sum(v >= p for v in row[:p])
            assert e == sum(v < p for v in row[p:])
            if e:
                self.cross.append((row, word))

    def turn(self, s, i):
        return rotate(s & self.cm, i, self.p) | (rotate(s >> self.p, i, self.q) << self.p)

    def density(self, s):
        return self.p*count(s >> self.p) - self.q*count(s & self.cm)

    def gain(self, s):
        # All true output deviations, with no Fourier computations.
        for i in range(self.n-1):
            r = self.turn(s, i)
            c0, u = r & 1, r >> self.p
            for (t, x, y), (row, word) in zip(self.ts, self.aux):
                scalar = c0 - ((r >> y) & 1) + ((u >> x) & 1) - (u & 1)
                if scalar > 0:
                    z = pre(row, r)
                    assert count(z) > count(s)
                    return z, word + (0,)*i

    def f_gain(self, s):
        for i in range(self.n-1):
            r = self.turn(s, i)
            if (r & 1) > ((r >> self.p) & 1):
                return pre(self.rows[1], r), (1,) + (0,)*i

    def phase(self, s):
        g = gcd(self.p, self.q)
        return all(((s >> x) & 1) == ((s >> (x % g)) & 1) for x in range(self.p)) and all(
            ((s >> (self.p+x)) & 1) == ((s >> (x % g)) & 1) for x in range(self.q))

    def correct_phase(self, s):
        g = gcd(self.p, self.q)
        stack, seen = deque([(s, ())]), {s}
        while stack:
            z, path = stack.popleft()
            for letter, row in enumerate(self.rows):
                nxt = pre(row, z)
                if count(nxt) != count(s) or not self.phase(nxt):
                    assert len(path)+1 <= g-1
                    trials = [(pre(row, self.turn(z, i)), (letter,)+(0,)*i+path) for i in range(g)]
                    for target, word in trials:
                        if count(target) > count(s):
                            return target, word, "phase-size"
                    assert all(count(target) == count(s) for target, _ in trials)
                    for target, word in trials:
                        increase = self.gain(target) or self.f_gain(target)
                        if increase:
                            result, final = increase
                            return result, final+word, "phase-corrected"
                    raise AssertionError("phase menu has no increasing continuation")
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append((nxt, (letter,)+path))
        raise AssertionError("phase exit absent")

    def expand(self, original, stats):
        s, word = original, ()
        while True:
            gain = self.gain(s)
            if gain:
                stats["nonblind"] += 1
            elif self.density(s) > 0:
                row, macro = self.cross[0]
                possible = [(pre(row, self.turn(s, i)), i) for i in range(self.n-1)]
                nxt, i = min(possible, key=lambda t: self.density(t[0]))
                assert self.density(nxt) < self.density(s) and count(nxt) == count(s)
                s, word = nxt, macro + (0,)*i + word
                stats["positive neutral descent"] += 1
                continue
            else:
                gain = self.f_gain(s)
                if gain:
                    stats["raw f expansion"] += 1
                else:
                    assert self.density(s) == 0 and self.phase(s)
                    nxt, suffix, event = self.correct_phase(s)
                    stats[event] += 1
                    gain = nxt, suffix
            result, suffix = gain
            word = suffix + word
            assert count(result) > count(original)
            replay = compose([self.rows[i] for i in word])
            assert pre(replay, original) == result
            stats["expanded"] += 1
            return result, word


def phase_gate(m):
    # Color-preserving gate makes the common phase quotient synchronizing.
    n = 2*m
    shift = list(range(n))
    shift[0], shift[m] = 1, m+1
    join = list(range(n))
    join[m] = 0
    return [shift, join]


def resonant(h, conjugate):
    m = 3*h
    assert gcd(h, 3) == 1
    ts = {i for i in range(1, m) if i % 3 in (0, 1)}
    perm = [next(j for j in range(m) if j % h == i % h and
                 j % 3 == (-i if conjugate else i) % 3) for i in range(m)]
    row = [m+i if i in ts else perm[i] for i in range(m)]
    row.extend(perm[i] if i in ts or i == 0 else m+i for i in range(m))
    return Table(m, m, row, phase_gate(m))


def random_table(p, q, k, rng):
    cross_c = set(rng.sample(range(p), k))
    cross_u = set(rng.sample(range(p, p+q), k+1))
    to_c = [i for i in range(p) if i not in cross_c] + sorted(cross_u)
    to_u = sorted(cross_c) + [i for i in range(p, p+q) if i not in cross_u]
    cy, uy = list(range(p))+[0], list(range(p+1, p+q))
    rng.shuffle(cy)
    rng.shuffle(uy)
    f = list(range(p+q))
    for i, x in list(zip(to_c, cy)) + list(zip(to_u, uy)):
        f[i] = x
    gate = list(range(p+q))
    gate[p] = 0
    merge_c = list(range(p+q))
    merge_c[0] = 1
    return Table(p, q, f, [gate, merge_c])


def shortest_pair(table, pair):
    seen = {pair}
    stack = deque([(pair, ())])
    while stack:
        pair, word = stack.popleft()
        for i, row in enumerate(table.rows):
            nxt = tuple(sorted({row[x] for x in pair}))
            if len(nxt) == 1:
                return word+(i,)
            if nxt not in seen:
                seen.add(nxt)
                stack.append((nxt, word+(i,)))
    raise AssertionError("unmergeable pair")


def separate_reset(m):
    p, q = m, m+1
    gate = list(range(p+q))
    gate[p] = 0
    row = [p+i+1 for i in range(p)] + [i % p for i in range(q)]
    table = Table(p, q, row, [gate])
    assert table.aux and not table.cross
    blocks = [tuple(range(p)), tuple(range(p, p+q))]
    words = []
    for block in blocks:
        # Find successive strictly growing true fibers via actual balanced macros.
        s = 1 << block[0]
        suffix = ()
        while count(s) < len(block):
            best = None
            for a, word in table.aux:
                for i in range(len(block)):
                    result = pre(a, table.turn(s, i))
                    if count(result) > count(s):
                        best = result, word + (0,)*i
                        break
                if best:
                    break
            assert best is not None
            s, initial = best
            suffix = initial + suffix
        words.append(suffix)
    joint = words[0]+words[1]
    image = tuple(sorted(set(compose([table.rows[i] for i in joint]))))
    assert len(image) == 2
    full = joint + shortest_pair(table, image)
    assert len(set(compose([table.rows[i] for i in full]))) == 1
    return len(full)


def main():
    stats = Counter()
    rng = Random(122)
    examples = 0
    for p, q, k in [(4,5,3), (6,7,5), (7,9,6), (8,10,7)]:
        for _ in range(4):
            table = random_table(p, q, k, rng)
            if not table.cross:
                continue
            for i in range(p+q):
                table.expand(1 << i, stats)
            for _ in range(100):
                table.expand(rng.randrange(1, table.all), stats)
            examples += 1
    print("random crossing tables", examples)
    for h in (5, 7, 10, 14):
        for twist in (False, True):
            table = resonant(h, twist)
            m = 3*h
            assert table.cross
            mask = sum(1 << i for i in range(m) if i % h == 0)
            phase = mask | (mask << m)
            assert table.phase(phase) and table.gain(phase) is None and table.f_gain(phase) is None
            table.expand(phase, stats)
            if twist:
                off = sum(1 << i for i in range(m) if i % 3 == 0)
                off |= sum(1 << (m+i) for i in range(m) if i % 3 != 1)
                assert table.gain(off) is None and table.density(off) == m*m//3
                diff = [((off >> (m+i)) & 1) - ((off >> i) & 1) for i in range(m)]
                assert diff == [0, 0, 1]*h
                table.expand(off, stats)
            # Grow one designated singleton to the complete table and replay one real word.
            s, word = 1, ()
            while s != table.all:
                s, initial = table.expand(s, stats)
                word = initial+word
            assert set(compose([table.rows[i] for i in word])) == {0}
            print("resonance", m, "twist", twist, "actual reset length", len(word))
    print("all-swap independent block words", [(m, separate_reset(m)) for m in (3, 5, 7, 13, 21)])
    print("actual extension steps", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
