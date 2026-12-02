"""Original-row replay for the three-orbit moment-amortized construction."""
from collections import Counter, deque
from itertools import product
from random import Random
from dense_unit_defect_check import compose, count, pre, rotate


class Triangle:
    def __init__(self, m, gate=1):
        self.m, self.gate = m, gate
        self.cm = (1 << m)-1
        self.all = (1 << (3*m))-1
        a = tuple(k*m+(i+1) % m for k in range(3) for i in range(m))
        h = list(range(3*m))
        for x, y in ((1, m+1), (m+2, 2*m+2)):
            h[x], h[y] = h[y], h[x]
        self.rows = [a]
        for color in range(2):
            local = list(range(3*m))
            local[color*m] += gate
            self.rows.append(compose([h, local]))
        f = list(range(3*m))
        f[m] = 0
        d = [i+int(i % m == 0) for i in range(3*m)]
        self.rows.extend([tuple(f), tuple(d)])
        for j in (1, 2):
            dev = [self.rows[j].count(i)-1 for i in range(3*m)]
            moments = [sum(h*dev[k*m+h] for h in range(m)) % m for k in range(3)]
            assert moments[j-1] == gate and sum(moments) == gate

    def counts(self, s):
        return tuple(count((s >> (k*self.m)) & self.cm) for k in range(3))

    def turn(self, s, i):
        return sum(rotate((s >> (k*self.m)) & self.cm, i, self.m) << (k*self.m) for k in range(3))

    def options(self, s, letters):
        for i in range(self.m):
            z = self.turn(s, i)
            for j in letters:
                yield pre(self.rows[j], z), (j,)+(0,)*i

    def tests(self, x):
        a, b, c = x
        return a-b, (self.m-2)*a+(3-self.m)*b-c

    def positive(self, s, stats):
        v, w = self.tests(self.counts(s))
        assert v > 0 or w > 0
        if v > 0:
            choices = self.options(s, (3,))
            stats["positive raw"] += 1
        else:
            choices = ((b, r+q) for a, q in self.options(s, (1,2)) for b, r in self.options(a, (3,)))
            stats["positive mixed"] += 1
        return next((z, word) for z, word in choices if count(z) > count(s))

    def zero_exit(self, s, stats):
        old = self.counts(s)
        queue, seen = deque([(s, ())]), {s}
        while queue:
            cur, suffix = queue.popleft()
            for j, row in enumerate(self.rows):
                z = pre(row, cur)
                if self.counts(z) != old:
                    assert len(suffix)+1 <= 3*self.m-3
                    corrected = [(pre(row, self.turn(cur, i)), (j,)+(0,)*i+suffix)
                                 for i in range(self.m)]
                    for cand, path in corrected:
                        if count(cand) > count(s):
                            stats["center direct"] += 1
                            return cand, path
                    assert all(count(cand) == count(s) for cand, _ in corrected)
                    for cand, path in corrected:
                        if max(self.tests(self.counts(cand))) > 0:
                            stats["center observed"] += 1
                            result, prefix = self.positive(cand, stats)
                            return result, prefix+path
                    raise AssertionError("no positively observed correction")
                if z not in seen:
                    seen.add(z)
                    queue.append((z, (j,)+suffix))
        raise AssertionError("zero subspace never escaped")

    def selected(self, seed, stats):
        s, word, charged = seed, (), set()
        while s != self.all:
            x = self.counts(s)
            options = list(self.options(s, (1,2)))
            gain = next(((z, w) for z, w in options if count(z) > sum(x)), None)
            if gain:
                stats["nonblind"] += 1
            else:
                assert all(count(z) == sum(x) for z, _ in options)
                assert self.gate*x[0] % self.m == self.gate*x[1] % self.m == 0
                vals = self.tests(x)
                if max(vals) > 0:
                    gain = self.positive(s, stats)
                elif min(vals) < 0:
                    assert x not in charged
                    charged.add(x)
                    gain = next((z, w) for z, w in options if self.counts(z)[:2] > x[:2])
                    level = "first" if self.counts(gain[0])[0] > x[0] else "second"
                    stats["neutral lex "+level] += 1
                else:
                    assert x[0] == x[1] == x[2]
                    gain = self.zero_exit(s, stats)
            z, initial = gain
            assert pre(compose([self.rows[i] for i in initial]), s) == z
            s, word = z, initial+word
        assert pre(compose([self.rows[i] for i in word]), seed) == self.all
        return len(word)


def main():
    stats = Counter()
    rng = Random(122)
    for m in (4,5,7,11,15,23):
        table = Triangle(m)
        lengths = [table.selected(1 << (k*m), stats) for k in range(3)]
        assert min(lengths) >= (m-1)**2
        print("m", m, "kernel", m, "original lengths from three targets", lengths)
        for _ in range(15):
            table.selected(rng.randrange(1, table.all), stats)
    table = Triangle(4, gate=2)
    blind = 0
    for s in range(1, table.all):
        if all(count(z) == count(s) for z, _ in table.options(s, (1,2))):
            x = table.counts(s)
            assert all(2*t % 4 == 0 for t in x[:2])
            blind += 1
            table.selected(s, stats)
    print("exhausted 4094 indicators for doubled phase jump, blind", blind)
    print("true move counts", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
