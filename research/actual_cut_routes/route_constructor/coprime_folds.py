"""Two singular raw menus on p*q states; each alone has unbounded minimum rank."""
from math import gcd
from pathlib import Path
import argparse
import json


def validate(p, q):
    if min(p,q)<3 or not (p%2 and q%2) or gcd(p,q)!=1:
        raise ValueError("choose coprime odd p,q >=3")


def raw_row(n, k, offset):
    # Both supports meet every residue modulo k exactly once.  Match equal
    # residues; all unmarked states stay fixed.  The two supports are disjoint.
    row = list(range(n))
    for j in range(k):
        source = (offset+2*j)%n
        dest_index = (j-(k+1)//2)%k
        dest = (offset+1+2*dest_index)%n
        assert dest%k == source%k
        row[source] = dest
    return row


def first_gain(target, n, k):
    # H(i) is the occupancy of a collection of k overlapping sets. No group
    # permutation is executed. The input alphabet contains each raw bridge.
    values = [0]*n
    for x in target:
        for j in range(k):
            values[(x-2*j)%n] += 1
    return next((i for i in range(n) if values[(i+1)%n]>values[i]),None)


def construct(p, q):
    validate(p,q)
    n = p*q
    target = {0}
    reversed_word, gains, stalls = [],[],[]
    while len(target)<n:
        start = len(target)
        k = p
        i = first_gain(target,n,p)
        if i is None:
            assert start%q==0
            stalls.append((start,sorted(target)))
            k=q
            i=first_gain(target,n,q)
            assert i is not None
        row=raw_row(n,k,i)
        target={x for x,y in enumerate(row) if y in target}
        assert len(target)>start
        gains.append((start,len(target)))
        reversed_word.append((k,i))
    word = reversed_word[::-1]
    image=set(range(n))
    for k,i in word:
        row=raw_row(n,k,i)
        image={row[x] for x in image}
    assert image=={0} and len(word)<=n-1
    # The first menu alone cannot cross residue classes. Therefore the first
    # silent target along this run must be the entire residue of zero.
    assert stalls and set(stalls[0][1])==set(range(0,n,p))
    return dict(states=n,p=p,q=q,first_stalls=[m for m,_ in stalls],word=word,
                backward_gains=gains,length=len(word),final=0)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    for p,q in ((3,5),(5,7),(7,11),(13,17),(29,31)):
        report=construct(p,q)
        if args.output:
            args.output.mkdir(parents=True,exist_ok=True)
            (args.output/f"fold_{p}_{q}.json").write_text(json.dumps(report,separators=(",",":"))+"\n")
        print(p,q,report["states"],report["length"],report["first_stalls"])
