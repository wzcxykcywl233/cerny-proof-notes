"""Test preservation of the canonical affine-basis score on real small DFA tables."""
from itertools import combinations_with_replacement, product
from fractions import Fraction
from collections import deque
import argparse
import json


def dot(score,t):
    return sum(x for i,x in enumerate(score) if t&(1 << i))


def push(row, trans):
    r = [0]*len(trans)
    for i,x in enumerate(row):
        r[trans[i]]+=x
    return tuple(r)


def independent(row, basis):
    v = list(map(Fraction,row))
    for i,b in sorted(basis.items()):
        if v[i]:
            c=v[i]
            v=[u-c*a for u,a in zip(v,b)]
    i=next((j for j,x in enumerate(v) if x),None)
    if i is None:
        return False
    v0=v[i]
    basis[i]=[x/v0 for x in v]
    return True


def strong(rows):
    n=len(rows[0])
    for start in range(n):
        reach={start}
        while True:
            step=reach|{op[x] for x in reach for op in rows}
            if step==reach:
                break
            reach=step
        if len(reach)!=n:
            return False
    return True


def test(rows):
    n=len(rows[0])
    full=(1<<n)-1
    identity=tuple(range(n))
    todo=deque([(identity,"")])
    maps={identity:""}
    tracked=[]
    while todo:
        m,w=todo.popleft()
        tracked.append((m,w))
        if len(w)>=n-1:
            continue
        for i,op in enumerate(rows):
            f=tuple(op[q] for q in m)
            if f not in maps:
                maps[f]=w+str(i)
                todo.append((f,w+str(i)))
    # Synchronizability of the whole original table.
    pairs={(x,y) for x in range(n) for y in range(x+1,n)}
    known={(q,q) for q in range(n)}
    while True:
        add={p for p in pairs-known if any(tuple(sorted((op[p[0]],op[p[1]]))) in known for op in rows)}
        if not add:
            break
        known.update(add)
    if not pairs<=known:
        return None
    basis={}
    score=[1]*n
    words=[]
    for mp,w in tracked:
        mass=push([1]*n,mp)
        if independent(mass,basis):
            words.append(w)
            for i in range(n):
                score[i]+=n*(mass[i]-1)
    # All physical words to the cutoff may rescue an otherwise bad choice.
    for t in range(1,full):
        if dot(score,t)<=0:
            continue
        growth=[]
        for op,w in tracked:
            back=sum(1<<i for i,x in enumerate(op) if t>>x&1)
            if bin(back).count('1')>bin(t).count('1'):
                growth.append((w,back,dot(score,back)))
        assert growth
        if all(s<=0 for w,back,s in growth):
            return {"rows":rows,"score":score,"basis_words":words,"target":t,
                    "positive":dot(score,t),"all_growing_words_modulo_equal_actions":growth}
    return {}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("n",type=int)
    parser.add_argument("--max",type=int,default=0)
    parser.add_argument("--strong",action="store_true")
    parser.add_argument("--no-constant",action="store_true")
    args=parser.parse_args()
    found=0
    seen=0
    sync=0
    sample=None
    for rows in combinations_with_replacement(product(range(args.n),repeat=args.n),2):
        if args.strong and not strong(rows):
            continue
        if args.no_constant and any(len(set(row))==1 for row in rows):
            continue
        if args.max and seen>=args.max:
            break
        seen+=1
        outcome=test(rows)
        if outcome is not None:
            sync+=1
        if outcome:
            found+=1
            if sample is None:
                sample=outcome
                print(json.dumps(outcome),flush=True)
    print(json.dumps({"tables":seen,"synchronizing":sync,"canonical_score_failed":found}),flush=True)
