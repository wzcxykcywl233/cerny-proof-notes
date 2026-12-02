"""Induced minimum rank and original subset-graph checks for delayed circles."""
from collections import deque
from itertools import combinations_with_replacement, product
from random import Random


def masks(row):
    out=[0]
    for m in range(1,1<<len(row)):
        b=m&-m
        out.append(out[m^b] | (1<<row[b.bit_length()-1]))
    return out


def min_rank(rows,n):
    if not rows:
        return n
    trans=[masks(a) for a in rows]
    full=(1<<n)-1
    seen={full}; todo=[full]; best=n
    for s in todo:
        for f in trans:
            y=f[s]
            if y not in seen:
                seen.add(y);todo.append(y)
                best=min(best,bin(y).count("1"))
                if best==1:return 1
    return best


def short_rows(letters,v,d):
    R=tuple(sorted(set(v)))
    idx={x:j for j,x in enumerate(R)}
    seen={R};layer={R};rows=set()
    for j in range(d+1):
        rows.update(tuple(idx[v[i]] for i in q) for q in layer)
        if j<d:
            layer={tuple(a[i] for i in q) for a in letters for q in layer}-seen
            seen.update(layer)
    return rows


def delay(k,e):
    n=k+e
    gate=list(range(n))
    if e:
        gate[0]=k
        gate[k:]=[*range(k+1,n),1]
    else:
        gate[0]=1
    return (tuple(list(range(k))+[0]*e),tuple(gate),
            tuple([(i+1)%k for i in range(k)]+[1]*e))


def direct_curves(letters,k,e):
    n=k+e; full=(1<<n)-1
    moves=[masks(a) for a in letters]
    rev=[[] for _ in range(full+1)]
    for x in range(1,full+1):
        for a in moves:rev[a[x]].append(x)
    def dist(sources,nexts):
        ds={s:0 for s in sources}; todo=deque(ds)
        while todo:
            x=todo.popleft()
            for y in nexts(x):
                if y not in ds:
                    ds[y]=ds[x]+1;todo.append(y)
        return ds
    pre=dist([full],lambda x:(a[x] for a in moves))
    tail=dist([1<<i for i in range(n)],lambda x:rev[x])
    opt=(n-1)*(k-1)
    assert tail[full]==opt,(n,k,opt,tail[full])
    tests=0
    for r in range(1,k):
        q=k-r;L=(k+r-1)//r;u=k-(L-1)*r;beta=e+1
        floorrot=(L-2)*(k-1)+(u-1)*L
        choices=[(d,d+tail[x]) for x,d in pre.items() if bin(x).count("1")<=r]
        for extra in range(beta*q+1):
            expected=beta*q+max(floorrot,(q-extra//beta-1)*(k-1))
            actual=min(d for d,pay in choices if pay<=opt+extra)
            assert expected==actual,(n,k,r,extra,expected,actual)
            tests+=1
    return tests


if __name__=="__main__":
    count=non=0
    for n in (2,3,4):
        alphabet=list(product(range(n),repeat=n))
        for a,b in combinations_with_replacement(alphabet,2):
            core=min_rank((a,b),n)
            for v in {a,b,tuple(a[b[i]] for i in range(n)),tuple(b[a[i]] for i in range(n))}:
                k=len(set(v))
                assert min_rank(short_rows((a,b),v,n-k+1),k)==core
                count+=1; non+=int(core>1)
    sharp=cuts=0
    for k in range(2,10):
        for e in range(14-k):
            letters=delay(k,e)
            assert min_rank(short_rows(letters,letters[0],e),k)==k
            assert min_rank(short_rows(letters,letters[0],e+1),k)==1
            cuts+=direct_curves(letters,k,e)
            sharp+=1
    print("raw word probes",count,"of which nonsynchronizing",non)
    print("strongly connected delayed tables",sharp,"cut/total comparisons",cuts)
