"""Select a minimum-rank raw word under an exact projected mean-return test."""
from collections import deque
from dataclasses import dataclass
from functools import reduce
from math import gcd


def primitive(values):
    divisor = reduce(gcd, (abs(x) for x in values), 0)
    return tuple(x // divisor for x in values) if divisor > 1 else tuple(values)


def push(mass, row):
    out = [0] * len(row)
    for i, x in enumerate(row):
        out[x] += mass[i]
    return tuple(out)


def pull(values, row):
    return tuple(values[x] for x in row)


def weighted(rows, weights):
    return tuple(sum(w*x for w,x in zip(weights,entries)) for entries in zip(*rows))


def dot(x, y):
    return sum(a*b for a,b in zip(x,y))


def compose(first, second):
    return tuple(second[q] for q in first)


class RowBasis:
    def __init__(self):
        self.pivots = {}

    def insert(self, row):
        remainder = row
        for index, vec in sorted(self.pivots.items()):
            if remainder[index]:
                u, v = remainder[index], vec[index]
                remainder = primitive([v*x-u*y for x,y in zip(remainder,vec)])
        lead = next((i for i, x in enumerate(remainder) if x), None)
        if lead is None:
            return False
        self.pivots[lead] = primitive(remainder)
        return True


@dataclass(frozen=True)
class Model:
    letters: dict
    entry: tuple
    probabilities: dict  # positive integer weights, normalized implicitly


class PhysicalMeanBuilder:
    def __init__(self, table):
        self.tab = table
        self.rows = {k:tuple(v) for k,v in table.letters.items()}
        if not self.rows or not table.entry or not table.probabilities:
            raise ValueError("need nonempty raw table, entry word, and middle alphabet")
        self.n = len(next(iter(self.rows.values())))
        if self.n < 1 or any(len(v)!=self.n or any(x not in range(self.n) for x in v)
                            for v in self.rows.values()):
            raise ValueError("not a complete deterministic table")
        if any(type(x) is not int or x<=0 for x in table.probabilities.values()):
            raise ValueError("support weights must be positive integers")
        self.names = tuple(table.probabilities)
        self.weights = tuple(table.probabilities.values())
        self.id = tuple(range(self.n))
        self.entry = self.evaluate(table.entry)
        self.core = tuple(sorted(set(self.entry)))
        self.r = len(self.core)
        self.s = tuple(int(i in self.core) for i in self.id)
        self.gamma = [self.rows[name] for name in self.names]
        self.mark = len(self.gamma)
        self.transitions = [*self.gamma, self.entry]
        self.verify_mean()
        self.samples = self.physical_basis()

    def evaluate(self, names):
        current = self.id
        for name in names:
            current = compose(current,self.rows[name])
        return current

    def verify_mean(self):
        mass = self.s
        for j in range(self.n):
            if primitive(push(mass,self.entry)) != self.s:
                raise ValueError(f"projected mean test failed at middle length {j}")
            mass = primitive(weighted([push(mass,a) for a in self.gamma],self.weights))

    def physical_basis(self):
        todo = deque([(self.s,())])
        tested = RowBasis()
        samples = []
        while todo:
            row, path = todo.popleft()
            if not tested.insert(row):
                continue
            samples.append((push(row,self.entry),path))
            for j, trans in enumerate(self.transitions):
                todo.append((push(row,trans),path+(j,)))
        return samples

    def witness(self, target):
        size = len(target)
        col = tuple(self.r*int(q in target)-size for q in self.id)
        for mass, path in self.samples:
            value = dot(mass,col)
            if value:
                pattern = path+(self.mark,)
                selected = pattern if value>0 else self.choose_positive(pattern,col)
                words = [self.tab.entry if j==self.mark else (self.names[j],) for j in selected]
                raw = tuple(c for word in words for c in word)
                assert len(raw) <= self.n+self.r*len(self.tab.entry)
                return raw
        return None

    def choose_positive(self, pattern, col):
        # Positive rescaling of each backward column preserves every choice.
        # While all conditional expectations are zero, retain the given
        # nonzero witness prefix. Once a branch is positive, maximize it.
        after = [None]*(len(pattern)+1)
        after[-1] = col
        for i in range(len(pattern)-1,-1,-1):
            if pattern[i] == self.mark:
                after[i] = pull(after[i+1],self.entry)
            else:
                after[i] = primitive(weighted([pull(after[i+1],a) for a in self.gamma],self.weights))
        assert dot(self.s,after[0]) == 0
        row, selected = self.s, []
        for i, original in enumerate(pattern):
            j = original
            if j != self.mark:
                values = [dot(row,pull(after[i+1],a)) for a in self.gamma]
                best = max(values)
                if best > 0:
                    j = values.index(best)
            row = push(row,self.transitions[j])
            selected.append(j)
        assert dot(row,col)>0
        return tuple(selected)

    def run(self):
        suffix = self.id
        frozen, expansions, events = {}, [], []
        while True:
            image = sorted({suffix[q] for q in self.core})
            assert all(sum(suffix[q]==p for q in self.core)==size for p,size in frozen.items())
            remaining = [q for q in image if q not in frozen]
            if not remaining:
                break
            terminal = remaining[0]
            while True:
                target = {q for q in self.core if suffix[q]==terminal}
                raw = self.witness(target)
                if raw is None:
                    frozen[terminal] = len(target)
                    events.append(("fixed",terminal,len(target)))
                    break
                step = self.evaluate(raw)
                assert {step[q] for q in self.core} <= set(self.core)
                suffix = compose(step,suffix)
                newsize = sum(suffix[q]==terminal for q in self.core)
                assert newsize > len(target)
                expansions.append(raw)
                events.append(("gain",terminal,len(target),newsize,len(raw)))
        word = self.tab.entry+tuple(c for raw in reversed(expansions) for c in raw)
        result = set(self.evaluate(word))
        assert result == frozen.keys()
        assert len(expansions) <= self.r-len(result)
        assert len(word) <= len(self.tab.entry)+(self.r-len(result))*(self.n+self.r*len(self.tab.entry))
        return dict(states=self.n,rank=self.r,minimum_rank=len(result),events=events,
                    word=list(word),word_length=len(word),full_image=sorted(result),
                    physical_basis_size=len(self.samples))


def phase_table(r, period, residual):
    # Each selected pair has both outcomes with equal probability and tick
    # moves only the physical phase. The full raw table can cross residual
    # classes even when the chosen Gamma cannot.
    if r%residual or r//residual < 4 or period<r//residual:
        raise ValueError("each residue class needs >=4 sites and enough phases")
    n = r*period
    tick, left, right = [],[],[]
    for j in range(period):
        base = j % (r//residual)
        offset = ((j+1)%period)*r
        match = []
        for c in range(residual):
            sites = [c+residual*((base+i)%(r//residual)) for i in range(4)]
            match.extend(((sites[0],sites[1]),(sites[2],sites[3])))
        l = list(range(r))
        h = list(range(r))
        for x,y in match:
            l[y], h[x] = x,y
        tick.extend(offset+x for x in range(r))
        left.extend(offset+x for x in l)
        right.extend(offset+x for x in h)
    f = tuple(q%r for q in range(n))
    # merge adjacent residual classes only if the actual run uses this letter
    extra = tuple(0 if q%r < residual else q%r for q in range(n))
    return Model(dict(tick=tick,left=left,right=right,entry=f,bridge=extra),
                 ("entry",),dict(tick=1,left=1,right=1))


def verify_report(model, report):
    states = set(range(len(next(iter(model.letters.values())))))
    for letter in report['word']:
        states = {model.letters[letter][q] for q in states}
    assert sorted(states)==report['full_image']


if __name__=="__main__":
    import argparse
    import json
    from pathlib import Path
    cmd = argparse.ArgumentParser()
    cmd.add_argument("--output",type=Path)
    args = cmd.parse_args()
    for r,period,residual in ((7,7,1),(10,5,2),(15,5,3),(12,9,2)):
        model = phase_table(r,period,residual)
        report = PhysicalMeanBuilder(model).run()
        verify_report(model,report)
        assert report["minimum_rank"]==residual
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/f"phase_{r}_{period}_{residual}.json").write_text(json.dumps(report,indent=2)+"\n")
        print(r,period,residual,report["minimum_rank"],report["word_length"],report["events"])
