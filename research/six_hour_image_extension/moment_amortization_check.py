"""Check the integer phase-moment implication and replay actual selected words."""
from collections import Counter, deque
from math import gcd
from random import Random
from dense_unit_defect_check import compose, count, pre, rotate


class Model:
    def __init__(self, p, q, rows, balanced):
        self.p, self.q, self.n = p, q, p+q
        self.cm = (1 << p)-1
        self.all = (1 << (p+q))-1
        a = tuple((i+1) % p for i in range(p)) + tuple(p+(i+1) % q for i in range(q))
        self.rows = [a] + [tuple(r) for r in rows]
        self.raw_f = next(i for i, r in enumerate(self.rows) if sum(x < p for x in r) > p)
        self.balanced = []
        self.cross = None
        self.moments = []
        for word in balanced:
            r = compose([self.rows[i] for i in word])
            dev = [r.count(i)-1 for i in range(self.n)]
            assert sum(dev[:p]) == sum(dev[p:]) == 0
            self.moments.append((sum(i*v for i, v in enumerate(dev[:p])) % p,
                                 sum(i*v for i, v in enumerate(dev[p:])) % q))
            self.balanced.append((tuple(word), r, dev))
            if any(v >= p for v in r[:p]):
                self.cross = self.balanced[-1]
        assert self.cross is not None

    def turn(self, mask, i):
        return rotate(mask & self.cm, i, self.p) | (rotate(mask >> self.p, i, self.q) << self.p)

    def counts(self, mask):
        return count(mask & self.cm), count(mask >> self.p)

    def kernel(self, c, u):
        return all((x*c*self.q+y*u*self.p) % (self.p*self.q) == 0 for x, y in self.moments)

    def density(self, mask):
        c, u = self.counts(mask)
        return self.p*u-self.q*c

    def gains(self, mask, menu):
        for i in range(self.n-1):
            s = self.turn(mask, i)
            for word, row, _ in menu:
                nxt = pre(row, s)
                if count(nxt) > count(mask):
                    return nxt, word+(0,)*i

    def raw_gain(self, mask):
        f = self.raw_f
        gain = self.gains(mask, [((f,), self.rows[f], ())])
        assert gain is not None
        return gain

    def equal_density_exit(self, mask):
        old = self.counts(mask)
        queue, seen = deque([(mask, ())]), {mask}
        while queue:
            z, path = queue.popleft()
            for j, r in enumerate(self.rows):
                nxt = pre(r, z)
                if self.counts(nxt) != old:
                    assert len(path)+1 <= self.n-2
                    options = [(pre(r, self.turn(z, i)), (j,)+(0,)*i+path) for i in range(self.n-1)]
                    for out, word in options:
                        if count(out) > sum(old):
                            return out, word, "zero mass gain"
                    assert all(count(out) == sum(old) for out, _ in options)
                    out, word = next((out, word) for out, word in options if self.density(out) < 0)
                    bigger, extra = self.raw_gain(out)
                    return bigger, extra+word, "zero mass negative"
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append((nxt, (j,)+path))
        raise AssertionError("sync assumption fails")

    def run(self, target, stats):
        s, suffix, charged = target, (), set()
        while s != self.all:
            gain = self.gains(s, self.balanced)
            if gain:
                new, word = gain
                stats["nonblind"] += 1
            else:
                x = self.counts(s)
                assert self.kernel(*x)
                if self.density(s) > 0:
                    assert x not in charged
                    charged.add(x)
                    macro, r, _ = self.cross
                    options = [(pre(r, self.turn(s, i)), macro+(0,)*i) for i in range(self.n-1)]
                    new, word = min(options, key=lambda o: self.density(o[0]))
                    assert count(new) == count(s) and self.counts(new)[0] > x[0]
                    stats["neutral"] += 1
                elif self.density(s) < 0:
                    new, word = self.raw_gain(s)
                    stats["negative"] += 1
                else:
                    new, word, event = self.equal_density_exit(s)
                    stats[event] += 1
            if count(s) < count(new):
                stats["strict"] += 1
            assert pre(compose([self.rows[i] for i in word]), s) == new
            suffix, s = word+suffix, new
        assert pre(compose([self.rows[i] for i in suffix]), target) == self.all
        return len(suffix)


def sparse(m, k):
    # One admissible phase, with displacement 1 on C, at arbitrarily low density.
    r = list(range(2*m))
    for i in range(1, k+1):
        u = m+k+i-1
        r[i], r[u] = u, i
    r[m] = 0
    hit = [i for i in range(m) if r[i] >= m and r[m+i] < m]
    assert hit == [k]
    return Model(m, m, [r], [(1,)+(0,)*k+(1,)])


def distort(p, q, random):
    # Two high-defect rows balanced on the circles, plus a raw positive drift.
    balanced = []
    for _ in range(2):
        e = random.randrange(1, min(p, q))
        c = [random.randrange(p) for _ in range(p-e)] + [p+random.randrange(q) for _ in range(e)]
        u = [random.randrange(p) for _ in range(e)] + [p+random.randrange(q) for _ in range(q-e)]
        random.shuffle(c)
        random.shuffle(u)
        balanced.append(c+u)
    f = [0 if i in (0, p, p+1) else i for i in range(p+q)]
    return Model(p, q, [f]+balanced, [(2,), (3,)])


def main():
    stats = Counter()
    rng = Random(122)
    counts, blind = 0, 0
    for p, q in ((3, 4), (4, 4), (4, 5), (5, 6)):
        for _ in range(3):
            table = distort(p, q, rng)
            for s in range(1, table.all):
                counts += 1
                if not table.gains(s, table.balanced):
                    assert table.kernel(*table.counts(s))
                    blind += 1
            for s in range(table.n):
                table.run(1 << s, stats)
            for _ in range(15):
                table.run(rng.randrange(1, table.all), stats)
    print("multi-defect checked indicators", counts, "blind", blind)
    for m, k in ((7, 2), (13, 3), (23, 4), (31, 5), (43, 6), (59, 7)):
        table = sparse(m, k)
        kernel = sum(table.kernel(c, u) for c in range(m) for u in range(m))
        assert kernel == m
        print("binary sparse table n", 2*m, "k", k, "K", kernel,
              "true reset", table.run(1, stats))
    print("true move counts", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
