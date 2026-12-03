"""Select actual words for one-hole cells, keeping positive mass surplus after each gain."""
from collections import Counter
import argparse
import json
from math import gcd
from pathlib import Path
from random import Random


def make_table(h, cells, seed, skew=True):
    if h < 5 or h % 2 == 0 or cells < 2:
        raise ValueError("this generator uses odd cell size >= 5 and at least two cells")
    rng = Random(seed)
    weights = [0] * h
    for j in range(1, (h + 1)//2):
        total = 2*cells + (cells if j == 1 else 0)
        weights[j] = 1 if skew else rng.randrange(1, 2*cells)
        weights[h - j] = total - weights[j]
    f = [h - 1] + list(range(1, h))
    available = Counter({i: weights[i] for i in range(1, h)})
    available.subtract(f)
    if any(v < 0 for v in available.values()):
        raise AssertionError("seed exhausted")
    pending = list(available.elements())
    rng.shuffle(pending)
    f += pending
    n = h*cells
    spin = [(i % h + 1) % h for i in range(n)]
    step = [min(i//h + 1, cells - 1)*h + i%h for i in range(n)]
    assert len(f) == n
    assert all(len(set(row)) < n for row in (spin, step, f))
    assert {f[f[q]] for q in range(n)} == set(range(1, h))
    assert len({f[spin[i]] for i in range(1,h)}) < h - 1
    return {"f": f, "spin": spin, "cell": step}


def run(rows, h, cells):
    n = h*cells
    r = h - 1
    f = rows["f"]
    weights = Counter(f)
    surplus = [0] + [weights[i]-cells for i in range(1,h)]
    pairs = [surplus[i]+surplus[h-i] for i in range(1,(h+1)//2)]
    generators = [i for i, s in enumerate(pairs,1) if s > 0]
    assert all(s >= 0 for s in pairs) and gcd(h,*generators) == 1
    anchor = max(range(1,h), key=surplus.__getitem__)
    target = {anchor}
    backwards = []
    while len(target) < r:
        before = sum(surplus[x] for x in target)
        assert before > 0
        counts = [sum(q in target for q in f[i*h:(i+1)*h]) for i in range(cells)]
        assert sum(counts) - cells*len(target) == before
        i = max(range(cells), key=counts.__getitem__)
        shadow = {j for j in range(h) if f[i*h+j] in target}
        assert len(shadow) > len(target)
        choices = []
        for shift in range(h):
            if shift in shadow and len(shadow) < h:
                continue
            new = {x for x in range(1,h) if (x+shift) % h in shadow}
            s = sum(surplus[x] for x in new)
            if len(new) > len(target) and s > 0:
                choices.append((shift, new, s))
        assert choices
        shift, chosen, after = min(choices, key=lambda item:item[0])
        word = ["spin"]*shift + ["cell"]*i + ["f"]
        backwards.append({"from": sorted(target), "to": sorted(chosen), "old_surplus": before,
                          "new_surplus": after, "cell": i, "rotation": shift, "word": word})
        target = chosen
    word = ["f"] + [letter for seg in reversed(backwards) for letter in seg["word"]]
    assert len(word) <= 1+(r-1)*(h+cells-1)
    # Verify words forward on all physical states and backward on the full core.
    states = set(range(n))
    for letter in word:
        states = {rows[letter][q] for q in states}
    assert states == {anchor}
    for event in backwards:
        images = list(range(1,h))
        for a in event["word"]:
            images = [rows[a][x] for x in images]
        assert [i for i,x in enumerate(images,1) if x in event["from"]] == event["to"]
    return {"N": n, "r": r, "first_middle": 1, "weight_min": min(weights.values()),
            "weight_max": max(weights.values()), "layers": len(backwards), "word_length": len(word),
            "result": anchor, "events": backwards, "word": word}


if __name__ == "__main__":
    flags = argparse.ArgumentParser()
    flags.add_argument("--output", type=Path)
    args = flags.parse_args()
    for h, cells, skew in ((9,6,True),(17,20,False),(33,21,True),(65,65,True),(101,100,False)):
        rows = make_table(h,cells,h+cells,skew=skew)
        result = run(rows,h,cells)
        print({k:v for k,v in result.items() if k not in ("word","events")}, flush=True)
        if args.output:
            args.output.mkdir(parents=True,exist_ok=True)
            (args.output/f"cells_{h}_{cells}.json").write_text(json.dumps(result,indent=2)+"\n")
