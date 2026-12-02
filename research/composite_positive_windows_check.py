from itertools import product
from fractions import Fraction
from math import gcd


def cycle(sizes):
    out = []
    for size in sizes:
        base = len(out)
        out.extend(base + (i + 1) % size for i in range(size))
    return out


def tree(r, root, joint, leaf1, leaf2, next_state):
    other = [i for i in range(r) if i not in (root, joint, leaf1, leaf2, next_state)]
    path = [leaf1, next_state, *other, joint, root]
    f = list(range(r))
    for i, j in zip(path, path[1:]):
        f[i] = j
    f[leaf2] = joint
    return f


def deviation(f):
    out = [-1] * len(f)
    for x in f:
        out[x] += 1
    return out


def rotations(v, a, depth):
    out = []
    for _ in range(depth + 1):
        out.append(v)
        temp = [0] * len(a)
        for i, j in enumerate(a):
            temp[j] = v[i]
        v = temp
    return out


def rank(rows):
    basis = {}
    for row in rows:
        row = list(map(Fraction, row))
        for j in sorted(basis):
            if row[j]:
                c = row[j]
                row = [a - c*b for a,b in zip(row,basis[j])]
        if any(row):
            j = next(j for j, x in enumerate(row) if x)
            c = row[j]
            basis[j] = [x/c for x in row]
    return len(basis)


def certify_machine(a, f):
    start = set(range(len(a)))
    for _ in a:
        start = {f[x] for x in start}
    assert len(start) == 1
    for maps in ([a, f],):
        def reach(reverse):
            seen = {0}
            while True:
                if reverse:
                    new = seen | {x for x in range(len(a)) if any(t[x] in seen for t in maps)}
                else:
                    new = seen | {t[x] for x in seen for t in maps}
                if seen == new:
                    return len(seen)
                seen = new
        assert reach(0) == reach(1) == len(a)


def balanced(rows, w):
    return all(sum(row[i]*c for row, c in zip(rows,w)) == 0 for i in range(len(rows[0])))


def positive_example():
    m, n = 6, 10
    g = gcd(m,n)
    a = cycle([m,n])
    f = tree(m+n,0,m,1,m+1,m+2)
    certify_machine(a,f)
    v = deviation(f)
    degree = m + n - g - 1
    rows = rotations(v,a,degree)
    weights = [sum(0 <= i - j*g < m for j in range(n//g)) for i in range(degree+1)]
    assert min(weights) > 0 and balanced(rows,weights) and rank(rows) == degree
    print(f'cycles 6+10: L={degree}, d={rank(rows)}, exact positive weights={weights}')


def sharp(p,q):
    n = p*q
    a = cycle([n,n])
    f = tree(2*n,0,p+q,p,q,n)
    certify_machine(a,f)
    v = deviation(f)
    assert all(x == int(i in (0,p+q))-int(i in (p,q)) for i,x in enumerate(v))
    # Second cycle has zero deviation, so eliminate its zero columns.
    rows = [row[:n] for row in rotations(v,a,n-1)]
    phi = (p-1)*(q-1)
    assert rank(rows) == phi
    counts = 0
    minimal = n
    first_dense = n
    for U,V in product(range(1,1<<p),range(1,1<<q)):
        # U and V are inactive residues. Also cover full support separately below.
        weights = [int(not(U >> (i%p) & 1)) + int(not(V >> (i%q) & 1)) for i in range(n)]
        S = [i for i,w in enumerate(weights) if w]
        if not S:
            continue
        counts += 1
        d = phi - (bin(U).count("1")-1)*(bin(V).count("1")-1)
        if n <= 15:
            assert rank(rows[i] for i in S) == d
            assert balanced(rows,weights)
        L = max(S)
        minimal = min(minimal,L-d)
        if len(S) == L+1:
            first_dense = min(first_dense,L)
    minimal = min(minimal,n-1-rank(rows))
    witness = [int(i%p != p-1)+int(i%q != q-1) for i in range(n)]
    assert balanced(rows,witness) and rank(rows[:-1]) == phi
    assert minimal == p+q-3 and first_dense == n-2
    print(f'p={p}, q={q}: supports={counts+1}, d_full={phi}, min(L-d)={minimal}, first dense L={first_dense}')


def check_power(p, k):
    n = p**k
    h = n // p
    a = cycle([n,n])
    path = [h,n] + [i for i in range(2*n) if i not in (0,h,n)] + [0]
    f = list(range(2*n))
    for x,y in zip(path,path[1:]):
        f[x] = y
    certify_machine(a,f)
    v = deviation(f)
    assert all(x == int(i == 0) - int(i == h) for i,x in enumerate(v))
    rows = [row[:n] for row in rotations(v,a,n-1)]
    best = n
    for mask in range(1,2**h):
        w = [(mask >> (i%h)) & 1 for i in range(n)]
        s = [i for i,x in enumerate(w) if x]
        assert balanced(rows,w)
        d = rank(rows[i] for i in s)
        assert d == (p-1)*bin(mask).count('1')
        best = min(best,max(s)-d)
    assert best == h-1
    print(f'n={n}, rank f={len(set(f))}, supports={2**h-1}, min(L-d)={best}')



if __name__ == '__main__':
    positive_example()
    for primes in [(2,3),(2,5),(3,5),(3,7),(5,7)]:
        sharp(*primes)
    for p,k in [(2,2),(2,3),(3,2),(2,4),(5,2),(3,3)]:
        check_power(p,k)
