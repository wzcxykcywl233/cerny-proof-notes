"""Direct r-state singular tables without an extra physical state or permutation."""
from collections import Counter
from pathlib import Path
from random import Random
import argparse
import json


def run(s, m, seed):
    h = 2*s + 1
    r = h-1
    assert m >= s >= 3
    labels = set(range(1,h))
    rng = Random(seed)
    batches = []
    for i in range(m):
        array = [v for j in range(1,s+1) for v in (h-j,h-j)] + [h-1]
        if i < s:
            array[2*i] = i+1
        rng.shuffle(array)
        rows = [(array[x], tuple(array[(q+x) % h] for q in range(1,h))) for x in range(h)]
        batches.append((Counter(array),rows))
    score = {q:sum(n[q] for n,rows in batches)-m for q in labels}
    assert sum(score.values()) == m
    ranks = []
    for n,rows in batches:
        flow = Counter()
        for omitted,row in rows:
            ranks.append(len(set(row)))
            assert Counter(row)+Counter([omitted]) == n
            for q,target in enumerate(row,1):
                flow[omitted,target] += score[q]
        assert all(sum(flow[p,q] for q in n) == sum(flow[q,p] for q in n) for p in n)
        assert all(flow[p,q]+flow[q,p]>=0 for p in n for q in n if p!=q)
        reached = {next(iter(n))}
        while True:
            larger = reached | {q for p in reached for q in n if flow[p,q]+flow[q,p]>0}
            if larger == reached:
                break
            reached = larger
        assert reached == set(n)
    assert min(ranks)>=s-1 and max(ranks)<=s+1<r
    anchor = max(labels,key=score.__getitem__)
    target = {anchor}
    events = []
    while target != labels:
        i = max(range(m),key=lambda k:sum(batches[k][0][q] for q in target))
        n,rows = batches[i]
        assert sum(n[q] for q in target)>len(target)
        for index,(missing,row) in enumerate(rows):
            new = {q for q,y in enumerate(row,1) if y in target}
            after = sum(score[q] for q in new)
            if len(new)>len(target) and after>0:
                events.append({"size":len(target),"new_size":len(new),"letter":[i,index],"score":after})
                target = new
                break
        else:
            raise AssertionError("positive-cut certificate produced no real letter")
    word = [step["letter"] for step in reversed(events)]
    states = set(labels)
    for i,index in word:
        row=batches[i][1][index][1]
        states = {row[q-1] for q in states}
    assert states == {anchor} and len(word)<=r-1
    return {"N":r, "number_of_raw_letters":m*h, "letter_min_rank":min(ranks),
            "letter_max_rank":max(ranks), "word_length":len(word), "events":events,"word":word}


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    for s,m in ((4,6),(9,10),(20,20),(36,40)):
        result = run(s,m,s*m)
        print({k:v for k,v in result.items() if k not in ("events","word")},flush=True)
        if args.output:
            args.output.mkdir(parents=True,exist_ok=True)
            (args.output/f"raw_{s}_{m}.json").write_text(json.dumps(result,indent=2)+"\n")
