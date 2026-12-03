"""A true two-fold first loss at a 5/8 fraction of the growing physical excess."""
from collections import Counter,deque

CORE=(0,4,7,11)
COLOR=(0, 2, 2, 3, 1, 1, 3, 2, 0, 0, 0, 3, 3, 1, 1, 2, 2, 2, 0, 1, 3, 3, 1, 0)


def model(scale,rank):
    assert scale>=1 and rank>=4
    n=24*scale+rank-4
    core=tuple(i*scale for i in CORE)+tuple(range(24*scale,n))
    f=tuple(core[COLOR[i//scale]] if i<24*scale else i for i in range(n))
    a=tuple((i+1)%(24*scale) if i<24*scale else i for i in range(n))
    rho={core[i]:core[(i+1)%rank] for i in range(rank)}
    return core,dict(a=a,f=f,b=tuple(rho[x] for x in f))


def cyclic_map(scale,rank,k):
    return tuple(COLOR[(s+k//scale)%24] for s in CORE)+tuple(range(4,rank))


def check(scale,rank):
    core,rows=model(scale,rank)
    n=len(rows['a'])
    assert set(rows['f'])==set(core) and all(rows['f'][q]==q for q in core)
    idx={q:i for i,q in enumerate(core)}
    positions=core
    for j in range(15*scale+1):
        actual=tuple(idx[rows['f'][x]] for x in positions)
        assert actual==cyclic_map(scale,rank,j)
        if j<15*scale:
            assert len(set(actual))==rank
        else:
            delta=tuple(Counter(actual)[i]-1 for i in range(rank))
            assert delta[:4]==(-1,1,1,-1) and not any(delta[4:])
        positions=tuple(rows['a'][x] for x in positions)
    gen=[cyclic_map(1,4,j) for j in range(15)]
    tree={tuple(range(4)):()};todo=deque(tree)
    while todo:
        p=todo.popleft()
        for j,g in enumerate(gen):
            q=tuple(g[x] for x in p)
            if q not in tree:
                tree[q]=tree[p]+(j,);todo.append(q)
    assert len(tree)==24 and (1,0,2,3) in tree
    print(n,rank,15*scale,delta[:4],tree[(1,0,2,3)])
    return tree


def reset(scale,rank):
    core,rows=model(scale,rank)
    base=(("a",15*scale),("f",1))
    switched=base+(("a",2*scale),("f",1),("a",3*scale),("f",1))
    maps={}
    def action(block):
        if block in maps: return maps[block]
        letter, length=block
        if length==1:
            value=rows[letter]
        else:
            half=action((letter,length//2))
            value=tuple(half[x] for x in half)
            if length%2: value=tuple(rows[letter][x] for x in value)
        maps[block]=value
        return value
    def follow(q,word):
        for block in word: q=action(block)[q]
        return q
    target={core[0]}
    back=[]
    while len(target)<rank:
        j=next(i for i in range(rank) if core[i] not in target and core[(i+1)%rank] in target)
        tail=(("b",j),) if j else ()
        for head in (base,switched):
            w=head+tail
            old=len(target)
            nxt={q for q in core if follow(q,w) in target}
            if len(nxt)>old:
                back.append(w);target=nxt;break
        else:
            raise AssertionError("certified positive sum gave no real extending word")
    word=(("f",1),)+tuple(z for block in reversed(back) for z in block)
    surviving=set(range(len(rows['f'])))
    for atom in word:surviving={action(atom)[x] for x in surviving}
    assert surviving=={core[0]}
    length=sum(n for _,n in word)
    assert length<=1+(rank-1)*(20*scale+rank+2)
    return length

if __name__=="__main__":
    for scale,r in ((1,4),(3,13),(31,51),(123,257)):
        check(scale,r)
        print("full reset",reset(scale,r))
