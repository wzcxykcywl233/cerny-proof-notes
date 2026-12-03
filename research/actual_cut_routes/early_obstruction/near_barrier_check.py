"""Exact N equiprobable abstract options. This constructs a count oracle, not a DFA."""
from collections import Counter
from itertools import combinations


def options(s,h,W):
    n=(2*h+1)*s
    bw=2*h+1
    assert 0<W<n
    middle=(h+2)*bw<=W<=(s-h-2)*bw
    result=Counter()
    if middle:
        if W%bw==0:
            z=W//bw
            result[z,z]=n-4
            for dx,dy in [(h,-h-1),(-h,h+1),(1,-1),(-1,1)]:
                result[z+dx,z+dy]+=1
        else:
            x0=W%h
            x0+=h*((W-bw*x0)//(bw*h))
            y0=(W-(h+1)*x0)//h
            right,rem=divmod(s*W-n*x0,h)
            assert not rem and 0<right<n
            result[x0,y0]=n-right
            result[x0+h,y0-h-1]=right
            (x,y),copies=result.most_common(1)[0]
            assert copies>2
            result[x,y]-=2
            result[x+1,y-1]+=1
            result[x-1,y+1]+=1
    else:
        z=W//bw
        rem=s*W-n*z
        if rem==0:
            result[z,z]=n-4
            for dx,dy in [(-1,0),(1,0),(0,-1),(0,1)]:
                result[z+dx,z+dy]+=1
        else:
            # residual high-bit probability in each coordinate, with all four
            # corners made positive by a nondegenerate 2-by-2 coupling.
            paired=max(1,2*rem-n+1)
            assert 0<paired<rem
            result[z+1,z+1]=paired
            result[z+1,z]=result[z,z+1]=rem-paired
            result[z,z]=n-2*rem+paired
    assert all(c>0 and 0<=x<=s and 0<=y<=s for (x,y),c in result.items())
    assert sum(result.values())==n
    assert sum(x*c for (x,y),c in result.items())==sum(y*c for (x,y),c in result.items())==s*W
    assert any((v[0]-u[0])*(w[1]-u[1])!=(w[0]-u[0])*(v[1]-u[1])
               for u,v,w in combinations(result,3))
    down=W-min((h+1)*x+h*y for x,y in result)
    assert down<=(1 if middle else bw)
    return result


if __name__=='__main__':
    for h,s in [(2,24),(3,30),(5,50),(8,56),(11,66)]:
        N=(2*h+1)*s
        for W in set((h+1)*x+h*y for x in range(s+1) for y in range(s+1))-{0,N}:
            options(s,h,W)
        print('h,s,N,protected_unit_levels',h,s,N,max(0,(s-2*h-4)*(2*h+1)+1))
