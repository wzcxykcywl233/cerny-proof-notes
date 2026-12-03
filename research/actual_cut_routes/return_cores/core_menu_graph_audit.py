"""Independent six-point hard-layer audit, using bitsets of transformation maps.

python3 core_menu_graph_audit.py 15
"""
from functools import lru_cache
from itertools import product, permutations, combinations
from math import gcd
import sys

bit_count = getattr(int, "bit_count", lambda n: bin(n).count("1"))

LIMIT = int(sys.argv[1]) if len(sys.argv)>1 else 15
N = 6
P = tuple(range(N))
PAIR = tuple((j,i) for i in P for j in range(i))
PAIR_ID = {frozenset(e): i for i,e in enumerate(PAIR)}
ALL = (1<<15)-1
FULL = (1<<6)-1
MAXROWS = 6**6
ALL_MAPS = (1<<MAXROWS)-1
def indices(bits):
    while bits:
        i = bits & -bits
        yield i.bit_length()-1
        bits ^= i

def partition(n, p=()):
    if len(p)==n:
        yield p
        return
    for x in range(max(p, default=-1)+2):
        yield from partition(n, p+(x,))

parts = list(partition(6))
assert len(parts)==203
chi=[7]*(1<<15)
omega=[1]*(1<<15)
for p in parts:
    proper=sum(1<<e for e,(x,y) in enumerate(PAIR) if p[x]!=p[y])
    chi[proper]=min(chi[proper],len(set(p)))
for k in range(2,7):
    for X in combinations(P,k):
        m=sum(1<<e for e,(x,y) in enumerate(PAIR) if x in X and y in X)
        omega[m]=k
for e in range(15):
    half=1<<e
    for m in range(1<<15):
        if m&half:
            omega[m]=max(omega[m],omega[m^half])
            chi[m^half]=min(chi[m^half],chi[m])
corerank=[(c if c<=2 else (c*2-2 if c<=4 and c==o else c*2-3 if c<=4 else c+2)) for c,o in zip(chi,omega)]
assert sorted(set(corerank))==list(range(1,9))
upper=[0]*(1<<15)
for m in range(1,1<<15):
    own=omega[m]-1
    upper[m]=max(upper[m^(1<<e)]+(own if corerank[m^(1<<e)]<corerank[m] else 0) for e in indices(m))
assert upper[ALL]==18

# A target coordinate is a row bit. Convert packed bytes to Python integers
# once, to avoid any dependence on a map ordering in the C++ search.
rows=list(product(P,repeat=6))
goal=tuple(P)
sz=(MAXROWS+7)//8
cells=[[bytearray(sz) for y in P] for x in P]
edges=[[bytearray(sz) for y in range(16)] for x in PAIR]
for i,r in enumerate(rows):
    b=1<<(i&7);j=i//8
    for x in P: cells[x][r[x]][j] |= b
    for e,(x,y) in enumerate(PAIR):
        to=15 if r[x]==r[y] else PAIR_ID[frozenset((r[x],r[y]))]
        edges[e][to][j]|=b
cells=[[int.from_bytes(v,'little') for v in a] for a in cells]
edges=[[int.from_bytes(v,'little') for v in a] for a in edges]
idrow=1<<rows.index(goal)
def join(bits):
    v=0
    for x in bits:v|=x
    return v

pin=set()
for p in parts:
    k=len(set(p))
    if k<2:continue
    same=[i for i,(a,b) in enumerate(PAIR) if p[a]==p[b]]+[15]
    hits=[join(edges[e][i] for i in same) for e in range(15)]
    for X in combinations(P,k):
        if len({p[x] for x in X})<k:continue
        pin.add(join(hits[e] for e,(a,b) in enumerate(PAIR) if a in X and b in X))
pin=tuple(sorted(pin,key=bit_count))
sym=tuple(permutations(P))
relabel=[]
for p in sym:
    dest=[PAIR_ID[frozenset((p[a],p[b]))] for a,b in PAIR]
    tab=[]
    for k in range(3):
        tab.append([sum(1<<dest[5*k+x] for x in indices(bits)) for bits in range(32)])
    relabel.append(tab)
def translate(m,s):
    a,b,c=relabel[s]
    return a[m&31]|b[(m>>5)&31]|c[m>>10]
@lru_cache(None)
def up_edges(m):
    return tuple(join(edges[e][j] for j in indices(m)) for e in range(15))
# Integer elimination normalized by the gcd is exact over the rationals.
def simplify(v):
    d=0
    for x in v:d=gcd(d,x)
    return tuple(x//d for x in v) if d else tuple(v)
def reduce_row(v,basis):
    for j,b in enumerate(basis):
        if not v[j]:continue
        if b is None:return j,v
        q=v[j];v=simplify(tuple(b[j]*x-q*y for x,y in zip(v,b)))
    return -1,v
def basis_of(seq):
    basis=[None]*6
    for v in seq:
        j,z=reduce_row(v,basis)
        if j>=0:basis[j]=z
        if all(basis):break
    return basis
cols=[]
for v in product((-1,0,1),repeat=6):
    if next((x for x in v if x),0)>0:
        cols.append(v)
ones=(1,)*6

def span_obstruction(which, maskq):
    chosen=[rows[i] for i in indices(which)]
    for v in cols:
        targets=sum(1<<x for x in P if v[x])
        if not (targets&maskq):continue
        basis=basis_of(tuple(v[j] for j in r) for r in chosen)
        if reduce_row(ones,basis)[0]>=0:maskq &= ~targets
        if not maskq:break
    return maskq
span_obstruction=lru_cache(30000)(span_obstruction)

def possible_root(live):
    return sum(1<<q for q in P if all(cells[i][q]&live for i in P))
@lru_cache(10000)
def selected_reset(selected):
    r=[rows[i] for i in indices(selected)]
    todo=[FULL];dist={FULL:0}
    for mask in todo:
        if dist[mask]>=LIMIT:continue
        sub=tuple(indices(mask))
        for a in r:
            after=sum(1<<k for k in {a[x] for x in sub})
            if bit_count(after)==1:return True
            if after not in dist:
                dist[after]=dist[mask]+1;todo.append(after)
    return False

def pay(live,requirements,roots):
    for q in indices(roots):
        obligations=set(h&live for h in (*requirements,*pin,*(cells[x][q] for x in P)))
        todo=[idrow];seen={idrow}
        for selected in todo:
            if selected_reset(selected):continue
            extra=min((b for b in obligations if not b&selected),default=None,key=bit_count)
            if extra is None:
                r=[rows[i] for i in indices(selected)]
                for v in cols:
                    if not v[q]:continue
                    basis=basis_of(tuple(v[z] for z in a) for a in r)
                    if reduce_row(ones,basis)[0]>=0:
                        extra=sum(1<<i for i in indices(live) if reduce_row(tuple(v[z] for z in rows[i]),basis)[0]>=0)
                        break
            if extra is None:return False
            for i in indices(extra):
                new=selected|(1<<i)
                if new not in seen:
                    seen.add(new);todo.append(new)
    return True

visited=0;covered=0
def walk(old,spent,live,requirements,syms):
    global visited,covered
    visited+=1
    now=spent+omega[old]-1
    if now>LIMIT:
        assert pay(live,requirements,possible_root(live)),('unproved chain endpoint',old,bit_count(live))
        covered+=1
        return
    valid=up_edges(old)
    new=(old-1)&old
    while new:
        if corerank[new]<corerank[old] and now+upper[new]>LIMIT:
            group=[]
            for s in syms:
                renamed=translate(new,s)
                if renamed<new:break
                if renamed==new:group.append(s)
            else:
                nxt=live
                for e in indices(new):nxt &= valid[e]
                roots=possible_root(nxt)
                if roots:
                    add=tuple(ALL_MAPS^valid[e] for e in indices(old^new))
                    req=requirements+add
                    if all(nxt&v for v in req) and all(nxt&v for v in pin):
                        if bit_count(nxt)>100 or span_obstruction(nxt,roots):
                            walk(new,now,nxt,req,group)
        new=(new-1)&old
walk(ALL,0,ALL_MAPS,(),range(len(sym)))
print('macro budget',LIMIT,'visited',visited,'directly covered terminals',covered)
