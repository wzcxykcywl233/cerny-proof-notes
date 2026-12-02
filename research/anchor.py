"""Build and replay return words for the single cyclic block inequality."""
from collections import deque
from pathlib import Path
from random import Random
import csv
from clock_and_ports import strong

ROOT=Path(__file__).resolve().parent


def experiment(b,rng):
    all_=(1<<b)-1;m=2;n=2*b
    qmaps=[(0,1),(1,0),(0,0),(1,1)]
    letters=[]
    for idx,q in enumerate(qmaps):
        a=[]
        for B,D in enumerate(q):
            if idx==0 and B==0:
                v=[(i+1)%b for i in range(b)]
            elif idx==0 and B==1:
                v=list(range(b));rng.shuffle(v)
            elif B==D:
                v=list(range(b))
            else:
                v=list(range(b));rng.shuffle(v)
                i,j=rng.sample(range(b),2);v[i]=v[j]
            a.extend(D*b+x for x in v)
        letters.append(a)
    if not strong(letters):
        return None
    inv=[[[] for _ in range(1<<b)] for _ in range(m)]
    for i,a in enumerate(letters):
        for C,D in enumerate(qmaps[i]):
            for s in range(1,all_+1):
                pre=sum(1<<k for k in range(b) if (1<<(a[C*b+k]%b))&s)
                if pre:inv[D][s].append((C,pre,i))
    # From every anchor singleton one can recover the whole anchor iff it is reachable by this inverse test.
    s=1;word=[];max_piece=0
    while s!=all_:
        todo=deque([(0,s)])
        parent={(0,s):None}
        target=None
        while todo:
            state=todo.popleft();D,t=state
            if D==0 and bin(t).count("1")>bin(s).count("1"):
                target=state;break
            for C,pre,i in inv[D][t]:
                if (C,pre) not in parent:
                    parent[C,pre]=state,i;todo.append((C,pre))
        if target is None:
            # All generated machines get a separate raw synchronization check in this case.
            from clock_and_ports import shortest
            assert shortest(letters) is None
            return None
        s=target[1];piece=[]
        while parent[target] is not None:
            target,i=parent[target];piece.append(i)
        assert len(piece)<=n+b-2
        word=piece+word
        max_piece=max(max_piece,len(piece))
    word=[2]+word  # letter 2 funnels the full state set into block 0
    image=set(range(n))
    for i in word:image={letters[i][q] for q in image}
    assert image=={0} and len(word)<=1+(b-1)*(n+b-2)
    return len(word),max_piece


def main():
    rng=Random(28211)
    with (ROOT/"anchor_checks.csv").open("w",newline="") as f:
        writer=csv.writer(f);writer.writerow(("b","generated","strong_sync","max_replayed_length","max_single_extension","extension_bound"))
        for b in range(3,9):
            results=[r for _ in range(65) if (r:=experiment(b,rng)) is not None]
            writer.writerow((b,65,len(results),max(r[0] for r in results),max(r[1] for r in results),3*b-2))


if __name__=="__main__":
    main()
