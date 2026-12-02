"""Construct an actual reset word from the small template orbit; use raw-row BFS to audit small tables."""
import argparse
from collections import deque
import random

def bits(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask^=bit
def size(mask):
    return bin(mask).count("1")
def image(mask,row):
    out=0
    for x in bits(mask):
        out|=1<<row[x]
    return out
def read(mask,word,rows):
    for c in word:mask=image(mask,rows[c])
    return mask
def check(p,s,seed):
    n=p*s
    full=(1<<n)-1
    perms=[]
    for j in range(p-1):
        tr=[]
        for i in range(p):
            b=j+1 if i==j else j if i==j+1 else i
            tr.extend(b*s+t for t in range(s))
        perms.append(tr)
    perms.append([(x//s)*s+(x%s+1)%s for x in range(n)])
    # Pair hole and duplicate labels by any bijection. This changes the kernels
    # of individual states while preserving the row's indegree difference.
    permuted=list(range(1,s))
    random.Random(seed).shuffle(permuted)
    gate=list(range(n))
    for t,z in zip([i for i in range(s) if i!=1],permuted):
        gate[s+t]=z
    rows=perms+[gate];f=len(perms)
    templates=[((1<<s)-1)<<(i*s) ^ 1<<(i*s+t) for i in range(p) for t in range(s)]
    first=(0,s+1)
    parents={first:None}
    todo=deque([first])
    # Conjugation is unnecessary. A forward suffix after the singular letter
    # translates the two template vectors in precisely the indicated way.
    while todo:
        x,y=todo.popleft()
        for c,r in enumerate(perms):
            edge=(r[x],r[y])
            if edge not in parents:
                parents[edge]=((x,y),c);todo.append(edge)
    words={}
    for e in parents:
        z=e;suffix=[]
        while parents[z] is not None:
            z,c=parents[z];suffix.append(c)
        words[e]=[f]+suffix[::-1]
    short=[(e,w) for e,w in words.items() if len(w)<=2*n-1]
    masks=[1<<i for i in range(n)]
    if n<=12:masks=list(range(1,full))
    def extension(mask):
        values=[size(mask&t) for t in templates]
        for (u,v),w in short:
            if values[u]>values[v]:
                pre=sum(1<<i for i in range(n) if read(1<<i,w,rows)&mask)
                assert size(pre)-size(mask)==values[u]-values[v]>0
                return pre,w
        raise AssertionError((p,s,mask))
    for mask in masks:extension(mask)
    dest=1<<permuted[0]
    target=sum(1<<i for i in range(n) if (1<<gate[i])&dest)
    tail=[f]
    segments=1
    while target!=full:
        target,w=extension(target);tail=w+tail;segments+=1
    assert read(full,tail,rows)==dest and len(tail)<=1+(n-2)*(2*n-1)
    print(dict(p=p,s=s,states=n,raw_letters=len(rows),checked_targets=len(masks),template_edges=len(words),reset_length=len(tail),segments=segments),flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed',type=int,default=44)
    args=parser.parse_args()
    for p,s in [(3,3),(6,3),(8,4),(12,6),(16,4)]:check(p,s,args.seed)
