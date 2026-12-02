"""Verify the forward-gate obstruction and replay the reverse-gate construction."""
from collections import deque


def table(d, p, surplus=1):
    x, y = p, p+1
    U = list(range(p+2,p+2+d))
    V = list(range(p+2+d,p+2+2*d+surplus))
    n = p+2+2*d+surplus
    f = list(range(p+2)) + [y if i%2 else x for i in range(1,d+1)] + [0]*d+[1]+[0]*(surplus-1)
    cycle = [y,x,*U,0,*V]
    g = list(range(n))
    for q, dest in zip(cycle,cycle[1:]+cycle[:1]):
        g[q] = dest
    a = [((q+1)%p if q<p else x+y-q) for q in f]
    b = f.copy()
    b[U[-2]] = f[U[-3]]
    return tuple(map(tuple,(f,g,a,b)))


def run(states, word, rows):
    for letter in word:
        states = [rows[letter][q] for q in states]
    return tuple(states)


def exits(starts, pool, rows):
    """Returns minimal distance and number of labeled shortest paths from all starts."""
    dist, count = {q:0 for q in starts}, {q:1 for q in starts}
    queue = deque(starts)
    while queue:
        q=queue.popleft()
        for row in rows:
            dest=row[q]
            if dest not in dist:
                dist[dest]=dist[q]+1
                count[dest]=0
                queue.append(dest)
            if dist[dest]==dist[q]+1:
                count[dest]+=count[q]
    distance=min(t for q,t in dist.items() if q not in pool)
    return distance,sum(count[q] for q,t in dist.items() if q not in pool and t==distance)


def verify(d, p):
    rows = table(d,p)
    f = rows[0]
    x,y=p,p+1
    D, K, S = set(range(p)),{x,y},tuple(range(p+2))
    frontier,seen={S},{S}
    singular=set()
    for level in range(d+1):
        for action in frontier:
            projected=tuple(f[q] for q in action)
            assert set(projected[:p])==D and set(projected[p:])<=K
            if len(set(projected))<len(S):
                assert level==d and projected[x]==projected[y]
                singular.add(projected)
        if level<d:
            following={tuple(row[q] for q in w) for w in frontier for row in rows}-seen
            seen.update(following)
            frontier=following
    assert singular
    UD={q for q,v in enumerate(f) if v in D}
    assert exits(D,UD,rows)==(d+2,1)
    assert exits(K,set(range(len(f)))-UD,rows)==(d+1,1)
    gate=(1,)*(d+2)+(0,)
    rev=(1,)*(d+1)+(0,)
    fold=(1,)*(d-1)+(3,0)
    cheap=(2,0)
    assert set(run(K,gate,rows))=={0}
    assert set(run(D,rev,rows))==D-{0} and run([x],rev,rows)==(0,)
    assert run((x,0),rev+rev,rows)==(1,1)
    start=range(len(f))
    word=(0,)+fold
    surviving=set(run(start,word,rows)); c=run([x],fold,rows)[0]
    tau=() if c==x else cheap
    def route_to_zero(states, tail):
        for k in range(p):
            path=cheap*k
            if 0 in run(states,path+tail,rows):
                return path
        raise AssertionError("disconnected projected cycle")
    lengths=[]
    while len(surviving)>1:
        old=len(surviving)
        step=()
        if not surviving&K:
            step=route_to_zero(surviving,())+gate
        marked=set(run(surviving,step,rows))
        if marked<=K:
            step+=fold
        else:
            assert marked&K
            prepare=route_to_zero(marked&D,fold+tau)+fold+tau
            aligned=set(run(marked,prepare,rows))
            assert {0,x}<=aligned
            step+=prepare+rev+rev
        surviving=set(run(surviving,step,rows))
        assert surviving<=set(S) and len(surviving)<old
        assert len(step)<=6*(p-1)+4*d+10
        lengths.append(len(step))
        word+=step
    assert set(run(start,word,rows))==surviving and len(surviving)==1
    return len(f),len(word),lengths


def check_branched(d, p, surplus, outer_copies, core_copies):
    base = table(d,p,surplus)
    originals = len(base[0])
    u1, v1 = p+2, p+2+d
    projection = list(range(originals)) + [v1]*outer_copies + [u1]*core_copies
    rows = [[row[q] for q in projection] for row in base]
    for clone in range(originals,len(projection)):
        original = projection[clone]
        rows.append([clone if q == original else q for q in rows[1]])
    for i,row in enumerate(rows):
        quotient = base[i] if i<4 else base[1]
        assert all(projection[dest] == quotient[q] for q,dest in zip(projection,row))
    outside = set(range(p))
    core = {p,p+1}
    def forward_ball(starts,radius):
        reached=set(starts)
        for _ in range(radius):
            reached.update({row[q] for row in rows for q in reached})
        return reached
    assert len(forward_ball(core,1))-2 == 1+core_copies
    assert len(forward_ball(outside,d))-p-d == outer_copies
    assert forward_ball({p},len(projection)) == set(range(len(projection)))
    assert forward_ball({0},len(projection)) == set(range(len(projection)))
    outer_pool={q for q,x in enumerate(rows[0]) if x<p}
    assert exits(outside,outer_pool,rows)[0] == d+surplus+1
    assert exits(core,set(range(len(projection)))-outer_pool,rows)[0] == d+1
    reverse=(1,)*(d+1)+(0,)
    assert set(run(outside,reverse,rows)) == outside-{0}
    assert run([p,0],reverse+reverse,rows) == (1,1)
    print('branched pool check',len(projection),'states; outer surplus',outer_copies,'core copies',core_copies)


if __name__=="__main__":
    for d,p in [(5,2),(5,3),(5,7),(6,4),(7,5),(9,11)]:
        print(d,p,*verify(d,p))
    for params in [(5,3,1,1,8),(6,5,13,2,30),(7,8,20,3,49)]:
        check_branched(*params)
