"""Run the integral-weight criterion on raw hypercube bit flips plus an arbitrary entry."""
import argparse
import json
from math import gcd
from pathlib import Path
from random import Random


def verify_cube(dimension, r, seed):
    n = 2**dimension
    q, rem = divmod(n, r)
    assert gcd(n, r) == 1 and r % 2 == 1
    weights = [q+i-r//2+(i<rem) for i in range(r)]
    assert min(weights) > 0 and sum(weights) == n
    ordered = sorted(weights)
    lowest = [sum(ordered[:i]) for i in range(r+1)]
    highest = [sum(ordered[-i:]) if i else 0 for i in range(r+1)]
    assert all(lowest[k] > highest[k-1] for k in range(1,r))
    f = list(range(r))
    tail = [i for i, value in enumerate(weights) for _ in range(value-1)]
    Random(seed).shuffle(tail)
    f.extend(tail)
    y = min(range(r),key=weights.__getitem__)
    target = {y}
    events = []
    while len(target) < r:
        k = len(target)
        mass = sum(weights[x] for x in target)
        old_d = n*k-r*mass
        assert old_d != 0
        best = None
        for shift in range(n):
            image = {x for x in range(r) if f[x ^ shift] in target}
            if len(image) > k:
                best = (shift,image)
                break
            if len(image) == k:
                new_mass = sum(weights[x] for x in image)
                if new_mass > mass and (best is None or new_mass > sum(weights[x] for x in best[1])):
                    best = (shift,image)
        assert best is not None
        shift, new = best
        new_d = n*len(new)-r*sum(weights[x] for x in new)
        if len(new) == k:
            assert old_d > 0 and new_d < old_d
            assert all(n*b*(old_d-new_d) >= r*(mass-highest[k-b])*old_d
                       for b in [min(range(1,k+1),key=lambda j:(mass-highest[k-j])/j)])
        events.append((shift,sorted(target),sorted(new)))
        target = new
    word = ["f"]
    for shift, _, _ in reversed(events):
        word += [j for j in range(dimension) if shift & (1<<j)] + ["f"]
    states = set(range(n))
    for letter in word:
        states = {f[x] for x in states} if letter == "f" else {x ^ (1<<letter) for x in states}
    assert states == {y}
    return {"N":n,"r":r,"number_of_distinct_weights":len(set(weights)),
            "weight_min":min(weights),"weight_max":max(weights),"word_length":len(word),
            "core_rounds":len(events),"word":word,"events":events}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    for dim, r in ((7,5),(10,9),(14,15),(16,25)):
        out = verify_cube(dim,r,dim+r)
        print({k:v for k,v in out.items() if k not in ("word","events")},flush=True)
        if args.output:
            args.output.mkdir(exist_ok=True,parents=True)
            (args.output/f"cube_{dim}_{r}.json").write_text(json.dumps(out,indent=2)+"\n")
