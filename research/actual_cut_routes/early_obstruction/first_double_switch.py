"""Raw first double defect and the second-return cancellation; standard Python."""
from collections import Counter, deque
from itertools import product


def table(m, length):
    r = 2 * m
    ports = [0, m, 2]
    color = list(range(r)) + [p for p in ports for _ in range(length)]
    n = len(color)
    advance = list(range(n))
    fire = color.copy()
    switch = color.copy()
    for track, p in enumerate(ports):
        first = r + length * track
        last = first + length - 1
        advance[p] = first
        for x in range(first, last):
            advance[x] = x + 1
        fire[last] = {0: 1, m: m+1, 2: 2}[p]
        switch[last] = {0: 2, m: m+1, 2: 1}[p]
    return r, {k: tuple(v) for k,v in dict(v=color,p=[(x+1)%r for x in color],
                                           a=advance,b=fire,g=switch).items()}


def read(rows, states, word):
    for letter in word:
        states = tuple(rows[letter][x] for x in states)
    return tuple(states)


def defect(image, r):
    counts = Counter(image)
    return tuple(counts[x]-1 for x in range(r))


def evaluate(m, length, exhaustive):
    r, rows = table(m,length)
    n = len(rows['v'])
    core = tuple(range(r))
    first = 'a'*length
    f, g = [read(rows,core,first+b+'v') for b in ('b','g')]
    kap = defect(f,r)
    assert kap == defect(g,r)
    assert all(kap[i]==kap[(i+m)%r] for i in core)
    assert f[2]==2 and g[2]==1 and g[0]==2
    assert all(f[(i+m)%r]==(f[i]+m)%r for i in core)
    assert g[2+m]!=(g[2]+m)%r
    if exhaustive:
        bad = set()
        for depth in range(length+2):
            for w in product(rows,repeat=depth):
                if len(set(read(rows,core,w+('v',)))) != r:
                    bad.add(''.join(w))
        assert bad == {first+'b',first+'g'}
    # Each additive noise term below is corrected by positive translated
    # first rows: sum of all m consecutive translates of kappa is zero.
    cyclic = [tuple(kap[(x-j)%r] for x in core) for j in range(m)]
    assert not any(map(sum,zip(*cyclic)))
    def check_sum(c):
        return tuple(sum(row[i] for row in c) for i in core)
    # A_2-A_3=-kappa translated by 2; both its signs are in the cone.
    lam = tuple(1 if i%m==2 else -1 if i%m==3 else 0 for i in core)
    assert cyclic[2]==tuple(-x for x in lam)
    assert check_sum([v for j,v in enumerate(cyclic) if j!=2])==lam
    # For any translated first row w, Delta_(wh)=kappa+w M_h.
    # Compose the positive sum for lambda with g, the positive sum for
    # -lambda with f, and add m separate copies of -kappa.
    real = []
    for j in range(m):
        tail = 'b' if j==2 else 'g'
        im = read(rows,core,first+'bv'+'p'*j+first+tail+'v')
        real.append(defect(im,r))
    for _ in range(m):
        real.extend(cyclic[1:])
    expected = tuple(1 if i==1 else -1 if i==2 else 0 for i in core)
    assert check_sum(real)==expected
    # Explicit ordinary reset on the core. Collapse quotient antipodal
    # classes by advancing one class at a time into its successor.
    reset='v'
    def gate(j):
        return 'p'*((-j)%r)+first+'bv'+'p'*j
    for j in range(m-1):
        reset += gate(j)
    stage = read(rows,range(n),reset)
    assert len(set(stage))==2
    reset+='p'*((2-stage[0])%r)+first+'gv'
    x,y=sorted(set(read(rows,range(n),reset)))
    if (y-x)%r>m:
        x,y=y,x
    assert 0<(y-x)%r<m
    while x!=y:
        reset+=gate(x)
        x=(x+1)%r
    assert len(set(read(rows,range(n),reset)))==1
    print('m',m,'L',length,'N',n,'first wait',length+1,'matched orbit',m,
          'explicit reset length',len(reset),'second-stage physical root',expected.index(1),expected.index(-1))


if __name__=='__main__':
    for m,L in ((5,2),(6,3),(9,2),(20,21)):
        evaluate(m,L,L<=3)


def lifted_check():
    m,length=5,2
    r, base = table(m,length)
    n=len(base['v'])
    shadow=2*n
    project=lambda q: 0 if q==shadow else q//2
    bit=lambda q: 1 if q==shadow else q%2
    color=lambda q: base['v'][project(q)]
    qs=range(2*n+1)
    rows={b:tuple(2*a[project(q)]+bit(q) for q in qs) for b,a in base.items()}
    rows['l']=tuple(shadow if color(q)==0 and bit(q)==1 else 2*color(q)+bit(q) for q in qs)
    rows['i']=tuple(0 if q==shadow else 2*color(q)+bit(q) for q in qs)
    rows['x']=tuple(2*color(q)+(1-bit(q)) for q in qs)
    for b in rows:
        raw=base.get(b,base['v'])
        assert all(project(rows[b][q])==raw[project(q)] for q in qs)
    root=defect(read(rows,range(2*r),'liv'),2*r)
    assert root[0]==1 and root[1]==-1
    assert defect(read(rows,range(2*r),'livx'),2*r)==tuple(-v for v in root)
    mult=0
    for b in ('b','g'):
        w='a'*length+b+'v'
        base_row=defect(read(base,range(r),w),r)
        for mask in range(1<<r):
            chosen=[2*j+((mask>>j)&1) for j in range(r)]
            assert defect([project(q) for q in read(rows,chosen,w)],r)==base_row
            mult+=1
    print('lift states',2*n+1,'paid core pairs',r,'first coarse failure',length+1,
          'first failing word/section combinations checked',mult)


if __name__=='__main__':
    lifted_check()
