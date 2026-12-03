"""Check original circular DFA words used for economical core cycles."""
from math import gcd

from near_interval_check import make_table, short_affine
from near_fiber_cycle_check import eval_from


def certificate(g, d):
    table = make_table(g,d)
    R = tuple(dict.fromkeys(table[1]))
    n,r = sum(g),len(g)
    g2=g+g
    E=lambda i,s:sum(g2[i:i+s])-d[i]
    good = []
    for s in range(1,r):
        x=max(E(i,s) for i in range(r))
        has_gap=x<min(E(i,s+1) for i in range(r))
        brute=[i for i in range(n) if all(table[1][(z+i)%n]==R[(j+s)%r] for j,z in enumerate(R))]
        assert has_gap==bool(brute)
        if has_gap:
            assert x in brute
            if gcd(r,s)==1:
                good.append((x,s))
    if not good:
        actual = [(x, tuple(table[1][(z+x)%n] for z in R)) for x in range(n)]
        perm = [images for _,images in actual if len(set(images))==r]
        return len(set(perm)),None
    x,s = min(good)
    cycle = (0,)*x+(1,)
    target=frozenset([R[0]])
    suffix=()
    bridges=0
    while len(target)<r:
        old = target
        K = [frozenset(q for q in range(n) if eval_from(table[1][q],cycle*j,table) in old) for j in range(r)]
        u = ()
        def opts():
            return [frozenset(y for y in R if eval_from(y,u,table) in Z) for Z in K]
        choices=opts()
        if max(map(len,choices))==len(old):
            u=short_affine(R,K[0],len(old),table)
            choices=opts()
            bridges+=1
        assert sum(map(len,choices))==r*len(old)
        j=max(range(r),key=lambda k:len(choices[k]))
        target=choices[j]
        step=u+(1,)+cycle*j
        assert len(target)>len(old)
        assert frozenset(z for z in R if eval_from(z,step,table) in old)==target
        suffix=step+suffix
    raw=(1,)+suffix
    assert {eval_from(q,raw,table) for q in range(n)}=={R[0]}
    cap=1+(r-1)*(n+(r-1)*(x+1))
    assert len(raw)<=cap
    return s,dict(reset=len(raw),N=n,r=r,length_cap=cap,raw_bridges=bridges)


if __name__=='__main__':
    direct=[([3,4,3]*3,[0,0,0]*3),([4,5,4]*3,[0,1,2]*3),
            ([10,11,10,11,10],[0,8,5,9,2]),
            ([7,8,7,8,8],[0,6,1,2,3])]
    for g,d in direct:
        s,data=certificate(g,d)
        assert data is not None
        print('short core cycle',s,data)
    for h,k,l in [(2,2,1),(7,5,5),(15,5,7),(23,8,8)]:
        g=[h]*l+[h+1]*k
        d=[0]*(l+k-1)+[h]
        permutations,ret=certificate(g,d)
        assert ret is None and permutations==1
        print('only identity return',dict(h=h,k=k,l=l,N=sum(g)))
