"""First matched double loss at precisely half surplus; single loss one beat later."""
from itertools import product
from first_double_switch import defect,read


def run(m,L):
    r=2*m
    core=tuple(range(r))
    f=core+(0,)*L+(m,)*L
    a=list(range(r+2*L))
    b=list(f)
    for label,start in ((0,r),(m,r+L)):
        a[label]=start
        for i in range(start,start+L-1):
            a[i]=i+1
        b[start+L-1]=(label+1)%r
    a[-1]=m
    rows={'v':f,'p':tuple((x+1)%r for x in f),'a':tuple(a),'b':tuple(b)}
    first='a'*L+'bv'
    later='a'*(L+1)+'bv'
    match=defect(read(rows,core,first),r)
    root=defect(read(rows,core,later),r)
    assert sum(i>0 for i in match)==2 and all(match[x]==match[(x+m)%r] for x in core)
    assert root==tuple(-1 if x==0 else 1 if x==1 else 0 for x in core)
    if L<=4:
        bad={''.join(w) for ell in range(L+2) for w in product(rows,repeat=ell)
             if len(set(read(rows,core,w+('v',))))!=r}
        assert bad=={'a'*L+'b'}
    reset='v'
    for i in range(r-1):
        reset+='p'*((-i)%r)+later+'p'*i
    assert len(set(read(rows,range(len(f)),reset)))==1
    print('N',len(f),'surplus',2*L,'first wait',L+1,'single at',L+2,'raw reset',len(reset))


if __name__=='__main__':
    for pars in ((5,2),(6,4),(13,27)):
        run(*pars)
