"""Exact finite relaxation certificate for the remaining single-birth windows k=9,...,14.
Assign each born hole a different eventual forbidden parity position and relax its moves
to arbitrary walks on the residue circle. Accounts for the required early backward step.
"""
import argparse


def min_relax(k, parity):
    m=2*k
    limit=10**6
    ordinary=[[0]*k for _ in range(m)]
    early_left=[[0]*k for _ in range(m)]
    for x in range(m):
        for j in range(k):
            t=2*j+parity
            d=min((x-t)%m,(t-x)%m)
            one_left=1+min((x-1-t)%m,(t-(x-1))%m)
            ordinary[x][j]=d
            early_left[x][j]=min(d+1,one_left)
    full=(1<<k)-1
    # Each entry holds (earlier cost, most recent cut and assignment); its transport cost
    # is paid when the next cut reveals whether the first move condition applies.
    layer={1<<j:{(0,j):0} for j in range(k)}
    for _ in range(1,k):
        following={}
        for mask, states in layer.items():
            base=[limit]*m
            forced=[limit]*m
            for (x,j),v in states.items():
                base[x]=min(base[x],v+ordinary[x][j])
                forced[x]=min(forced[x],v+early_left[x][j])
            best=[]
            for z in range(m):
                b=forced[(z-1)%m]
                for x in range(m):
                    s=(x+1-z)%m
                    if s:
                        b=min(b,base[x]+s)
                best.append(b)
            remaining=full^mask
            while remaining:
                bit=remaining&-remaining
                j=bit.bit_length()-1
                remaining-=bit
                target=following.setdefault(mask|bit,{})
                for z,cost in enumerate(best):
                    key=z,j
                    target[key]=min(target.get(key,limit),cost)
        layer=following
    return min(v+ordinary[x][j] for (x,j),v in layer[full].items())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--low',type=int,default=9)
    p.add_argument('--high',type=int,default=14)
    args=p.parse_args()
    for k in range(args.low,args.high+1):
        vals=[min_relax(k,r) for r in (0,1)]
        if 9<=k<=14:
            assert min(vals)==3*k-4,(k,vals)
        print(k,vals,flush=True)
