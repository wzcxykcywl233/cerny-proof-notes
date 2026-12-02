"""Independent power-automaton BFS, including min/max excursion time among all optimal words."""
from pathlib import Path
import csv
from forced_excursions import excursion_cost

ROOT=Path(__file__).resolve().parent


def bfs(b,starts,anchor=False):
    all_=(1<<b)-1
    def rot(z):
        return ((z<<1)&all_)|(z>>(b-1))
    def merge(z):
        return (z&(all_>>1))|(z>>(b-1))
    layer={starts:(0,0)}
    seen={starts}
    depth=0
    while layer:
        ends=[cost for (x,y),cost in layer.items()
              if (x==0 and y!=0 and y&(y-1)==0) or
                 (y==0 and x!=0 and x&(x-1)==0)]
        if ends:
            return depth,min(v[0] for v in ends),max(v[1] for v in ends)
        next_layer={}
        for (x,y),(lo,hi) in layer.items():
            for nx,ny in ((rot(x),rot(y)),(merge(y),merge(x)),(x|merge(y),0)):
                target=(nx,ny)
                if target in seen:
                    continue
                charge=int(anchor and bool(y or ny))
                prev=next_layer.get(target)
                proposed=(lo+charge,hi+charge)
                next_layer[target]=proposed if prev is None else (min(proposed[0],prev[0]),max(proposed[1],prev[1]))
        seen.update(next_layer);layer=next_layer;depth+=1
    raise AssertionError("No synchronizing word")


def raw_maps(b):
    f=lambda i:0 if i==b-1 else i
    return (tuple(B*b+(i+1)%b for B in (0,1) for i in range(b)),
            tuple((1-B)*b+f(i) for B in (0,1) for i in range(b)),
            tuple(i if B==0 else f(i) for B in (0,1) for i in range(b)))


def principal_class_count(maps,x,y):
    # Generate the least invariant equivalence containing x~y.
    n=len(maps[0]);parent=list(range(n))
    def find(q):
        while parent[q]!=q:
            parent[q]=parent[parent[q]];q=parent[q]
        return q
    todo=[(x,y)]
    while todo:
        x,y=todo.pop()
        a,b=find(x),find(y)
        if a==b:continue
        parent[a]=b
        todo.extend((g[x],g[y]) for g in maps)
    return len({find(i) for i in range(n)})


def main():
    with (ROOT/"quadratic_trips.csv").open("w",newline="") as f:
        writer=csv.writer(f)
        writer.writerow(("b","states","full_reset","anchor_reset","min_excursion_time","max_excursion_time","completed_long_trips","least_closed_excursion","congruences_checked"))
        for b in range(3,16):
            full=(1<<b)-1
            L=(b-1)**2
            global_rt,_,_=bfs(b,(full,full))
            anchor_rt,lo,hi=bfs(b,(full,0),True)
            complete=(b-1)//2
            assert global_rt==L+1 and anchor_rt==L
            assert lo==hi==complete*(b+1)+int(b%2==0)
            maps=raw_maps(b)
            e=excursion_cost(b,maps,0) if b<=11 else ""
            assert e in ("",2*(b-1))
            checked=0
            for x in range(2*b):
                for y in range(x):
                    assert principal_class_count(maps,x,y)==(2 if x//b==y//b else 1)
                    checked+=1
            writer.writerow((b,2*b,global_rt,anchor_rt,lo,hi,complete,e,checked))
        f.flush()
    print("Full, block and optimal-path excursion costs verified.")


if __name__=="__main__":
    main()
