"""Independent raw binary-table checks, including all larger predecessor images."""
import argparse
from collections import deque
from fixed_alphabet_image_check import costs,sc
from rotating_fold_check import raw,row_action


def binary(m):
    a,b,f=raw(m)
    n=2*m
    bit0=f+b
    bit1=[n+i for i in range(n)]+a
    return [bit0,bit1]


def reset(rows):
    acts=[row_action(row) for row in rows]
    full=(1<<len(rows[0]))-1
    q=deque([(full,0)])
    seen={full}
    while q:
        x,d=q.popleft()
        if x & (x-1)==0:
            return d
        for act in acts:
            child=act(x)
            if child not in seen:
                seen.add(child)
                q.append((child,d+1))
    raise AssertionError('non-synchronizing')


def short_upper(m):
    k=m//2
    a,b,f=map(row_action,raw(m))
    def apply(x,w):
        for c in w:
            x=(a,b,f)[c](x)
        return x
    full=(1<<(2*m))-1
    M=(1<<m)-1
    target=sum(1<<i for i in range(0,2*m,2))
    H=[0]*(m-1)+[1,2]
    W=[0]*(m-1)+[1,0,0,0,2]
    original=[2]+W*(k-1)+[0]*(m-1)+[1]
    assert len(original)==m*k+4*k-3
    assert apply(full,original)&~target==0
    assert sum([2,2,1][c] for c in original)==2*m*k+7*k-6
    if k>=4:
        words=[2]+W*(k-4)+[0]*(m-1)+[1]+[0]*5+[2]+H+[1]+H+[1,0,0,1]+[0]*(m-3)+[1]
        assert len(words)==m*k+4*k-4
        assert not apply(full,words)&~target
    for i in range(m):
        assert apply(1<<i,W)==1<<(1 if i==0 else (i+2)%m)
    rawreset=[2]+(H+[1])*(m-2)+H
    enc={0:[1,1],1:[1,0],2:[0]}
    whole=[0]+[bit for c in rawreset for bit in enc[c]]
    assert len(whole)==2*m*m+m-3
    moves=list(map(row_action,binary(m)))
    x=(1<<(4*m))-1
    for bit in whole:
        x=moves[bit](x)
    assert x and not x&(x-1)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-m',type=int,default=8)
    args=p.parse_args()
    print('m binary_states reachable_images e rt')
    for m in range(2,130,2):
        short_upper(m)
        if m<=args.max_m:
            rows=binary(m)
            sc(rows)
            s=sum(1<<i for i in range(0,2*m,2))
            n,e=costs(rows,s)
            rt=reset(rows)
            assert rt==2*m*m+m-3 and e>=m*m
            print(m,4*m,n,e,rt,flush=True)


if __name__=='__main__':
    main()
