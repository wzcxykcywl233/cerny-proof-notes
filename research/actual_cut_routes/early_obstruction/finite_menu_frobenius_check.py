"""Exact ranks on finite affine groups, then a bounded raw-menu replay."""

from itertools import product


class Field:
    def __init__(self, p, low_coefficients):
        self.p = p
        self.degree = len(low_coefficients)
        self.modulus = low_coefficients
        self.q = p**self.degree
        self.digits = [tuple((i // p**j) % p for j in range(self.degree)) for i in range(self.q)]
        self.add = [[self.pack([(a+b) % p for a,b in zip(x,y)]) for y in self.digits] for x in self.digits]
        self.mul = [[self.product(x,y) for y in self.digits] for x in self.digits]

    def pack(self, xs):
        return sum(value * self.p**i for i,value in enumerate(xs))

    def product(self, xs, ys):
        coeff = [0] * (2*self.degree-1)
        for i,a in enumerate(xs):
            for j,b in enumerate(ys):
                coeff[i+j] += a*b
        for i in reversed(range(self.degree,len(coeff))):
            for j,c in enumerate(self.modulus):
                coeff[i-self.degree+j] -= coeff[i]*c
        return self.pack([c % self.p for c in coeff[:self.degree]])


def generated(elements, op, identity):
    seen = {identity}
    queue = [identity]
    for x in queue:
        for y in elements:
            z = op[x][y]
            if z not in seen:
                seen.add(z)
                queue.append(z)
    return frozenset(seen)


def rank_difference(p, q):
    inverse = {point:index for index,point in enumerate(p)}
    perm = [inverse[y] for y in q]
    seen = set()
    cycles = 0
    for x in range(len(p)):
        if x not in seen:
            cycles += 1
            while x not in seen:
                seen.add(x)
                x = perm[x]
    return len(p)-cycles


def exhaustive(field):
    n = field.q
    slopes = {generated([k],field.mul,1) for k in range(1,n)}
    spaces = {frozenset({0})}
    todo = list(spaces)
    for sub in todo:
        for x in range(n):
            if x not in sub:
                new = generated([*sub,x],field.add,0)
                if new not in spaces:
                    spaces.add(new)
                    todo.append(new)
    checks = 0
    for kset in slopes:
        stable = [w for w in spaces if all(field.mul[a][x] in w for a in kset for x in w)]
        for w in stable:
            if len(w) == n:
                continue
            u = next(u for u in stable if w & u == {0} and len(w)*len(u) == n)
            if len(kset)>1:
                k = next(k for k in kset if k!=1)
                d = [0]*n
                for x,y in product(w,u):
                    d[field.add[x][y]] = field.add[x][field.mul[k][y]]
            for a,b in product(kset,range(n)):
                g = [field.add[field.mul[a][x]][b] for x in range(n)]
                if len(kset)>1:
                    rank = rank_difference([d[g[x]] for x in range(n)], [g[d[x]] for x in range(n)])
                    assert rank == (0 if b in w else n-n//field.p)
                else:
                    same = sum(any(field.add[x][s] == g[x] for s in w) for x in range(n))
                    assert same == (n if b in w else 0)
                if b not in w:
                    same_orbit = sum(any(field.add[field.mul[z][x]][s] == g[x] for z in kset for s in w) for x in range(n))
                    assert same_orbit == (len(kset)-1)*len(w)
                checks += 1
    return checks


def raw_replay(q, delay, cap):
    # Prime q, primitive slope 3 for q=17. A pure 'a' run advances a phase;
    # pure 'c' first violates injectivity on cap+1 consecutive steps.
    gate = q*delay
    size = gate+cap
    def color(x):
        return x % q if x < gate else 0
    actions = []
    for letter in 'abc':
        row = []
        for x in range(size):
            i = color(x)
            if letter == 'a':
                phase = x//q if x<gate else 0
                new = q*(phase+1)+i if phase+1 < delay else (3*i)%q
            elif letter == 'b':
                new = (i+1)%q
            elif x >= gate:
                new = x+1 if x+1<size else 1
            else:
                new = gate if i==0 else i
            row.append(new)
        actions.append(row)
    start = tuple(range(q))
    seen = {start}
    layer = {start}
    slope_depth = None
    for depth in range(1,cap+1):
        following = set()
        for state in layer:
            for op in actions:
                image = tuple(op[x] for x in state)
                if image in seen:
                    continue
                seen.add(image)
                following.add(image)
                point_map = tuple(map(color,image))
                a = (point_map[1]-point_map[0])%q
                assert a and all(point_map[i] == (a*i+point_map[0])%q for i in range(q))
                if a!=1 and slope_depth is None:
                    slope_depth = depth
        layer = following
    assert slope_depth == delay
    failing = start
    for _ in range(cap+1):
        failing = tuple(actions[2][x] for x in failing)
    assert len(set(map(color,failing))) == q-1
    cutoff = min(cap,1+4*(size-q)//q)
    assert delay <= cutoff < cap
    return size, cutoff, len(seen)


if __name__ == '__main__':
    for p,polynomial in [(3,[0]),(5,[0]),(7,[0]),(2,[1,1]),(2,[1,1,0]),(3,[1,0])]:
        f = Field(p,polynomial)
        print('field', f.q, exhaustive(f))
    for delay in (2,3,4):
        print('raw', delay, raw_replay(17,delay,8*delay))
