"""Exact reachable-image, reset, and positive path upper costs from primitive rows."""
import argparse
from collections import deque
from fixed_alphabet_image_check import binary, count, costs, sc


def row_action(row):
    parts = []
    for off in range(0,len(row),8):
        part = [0]
        for to in row[off:off+8]:
            part += [v | (1 << to) for v in part]
        parts.append(part)
    def action(s):
        t = 0
        for part in parts:
            t |= part[s & 255]
            s >>= 8
        return t
    return action


def raw(m):
    n,d = 2*m,m-2
    b = list(range(n))
    b[d],b[d+1] = b[d+1],b[d]
    return [[(i+1)%n for i in range(n)],b,[i%m for i in range(n)]]


def coeffs(m, actions):
    full = (1<<(2*m))-1
    S = sum(1<<i for i in range(0,2*m,2))
    L = (1<<m)-1
    a,b,f = actions
    def word(x, pat):
        for l in pat:
            x = actions[l](x)
        return x
    H = [0]*(m-1)+[1,2]
    assert all(word(1<<i,H)==1<<((i-1 if i else m-2)) for i in range(m))
    assert all(word(1<<i,H+[1])==1<<(m-1 if i in {0,m-1} else i-1) for i in range(m))
    w = [2]+(H+[1])*(m-2)+H
    assert len(w)==m*m+m-2 and count(word(full,w))==1
    g = H+[0,2,0,2]
    assert all(word(1<<i,g)==1<<(0 if i==0 else (i+1)%m) for i in range(m))
    layers = [[full]]
    seen = {full}
    rt = loose = exact = None
    loose_rank = None
    for d,layer in enumerate(layers):
        next_layer = []
        for x in layer:
            assert count(x)<=m or x==full
            if rt is None and count(x)==1:
                rt = d
            if loose is None and x & ~S==0:
                loose,loose_rank = d,count(x)
            if exact is None and x==S:
                exact = d
            if rt is not None and exact is not None and loose is not None:
                assert loose>=1+m*m//2 and rt>=1+m*(m-1)
                return rt,loose,loose_rank,exact,len(seen)
            for action in actions:
                child = action(x)
                if child not in seen:
                    seen.add(child)
                    next_layer.append(child)
        assert next_layer
        layers.append(next_layer)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m",type=int,default=8)
    parser.add_argument("--binary-max-m",type=int,default=4)
    args=parser.parse_args()
    print("m n3 rt e rank e_exact states_seen e_binary",flush=True)
    for m in range(2,args.max_m+1,2):
        rows=raw(m)
        sc(rows)
        rt,loose,rk,eq,seen=coeffs(m,[row_action(x) for x in rows])
        eb="-"
        if m<=args.binary_max_m:
            b=binary(rows)
            sc(b)
            target=sum(1 << (3*i) for i in range(0,2*m,2))
            _,eb=costs(b,target)
            assert eb>=loose
        print(m,2*m,rt,loose,rk,eq,seen,eb,flush=True)


if __name__=="__main__":
    main()
