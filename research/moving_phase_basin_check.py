"""Explore the moving-layer construction directly from its seven raw rows."""
from collections import deque
from itertools import product, combinations
import json
from pathlib import Path


def rows_for(p):
    extra = 2*p
    base = [2*((x//2+1) % p) + x % 2 for x in range(extra)] + [2]
    rows = {name: base.copy() for name in ("a","v","e","f0","f1","fz","F")}
    for i in range(4):
        rows["v"][i] ^= 1
    rows["e"][2*(p-1)] = extra
    rows["f0"][0], rows["f1"][1], rows["fz"][extra] = 4,5,4
    rows["F"][0], rows["F"][1], rows["F"][extra] = 4,5,4
    return rows


def apply(states, row):
    return {row[x] for x in states}


def replay(states, word, rows):
    for a in word:
        states = apply(states, rows[a])
    return states


def cyclic_components(row):
    seen, cycles = set(), 0
    for x in range(len(row)):
        path = set()
        while x not in seen and x not in path:
            path.add(x)
            x = row[x]
        cycles += x in path
        seen.update(path)
    return cycles


def shortest(p, states, rows):
    start = tuple(sorted(states))
    seen = {start}
    todo = deque([(start,0)])
    while todo:
        source,d = todo.popleft()
        if len(source) == 1:
            return d
        for row in rows.values():
            dest = tuple(sorted(apply(source, row)))
            if dest not in seen:
                seen.add(dest)
                todo.append((dest,d+1))
    raise AssertionError("unreachable singleton")


def check(p):
    rows = rows_for(p)
    extra = 2*p
    states = set(range(extra+1))
    phase = [i//2 for i in range(extra)] + [0]
    for row in rows.values():
        assert len(set(row)) < len(row) and cyclic_components(row) >= 2
        assert all((phase[row[x]]-phase[x]) % p in (1,2) for x in states)
    # Reconstruct the exposed phase/gate dictionaries by inspecting every row;
    # deliberately discard F, which gives a simpler special-case shortcut.
    letters = ("f0","f1","fz")
    feasible = {}
    for lag in range(1,p):
        for j in range(p):
            basin = [x for x in states if phase[x] == j]
            outliers = [x for x in states if phase[x] == (j-lag) % p]
            choices = {}
            for a in letters:
                row = rows[a]
                if all(phase[row[y]] == (j+1) % p for y in basin):
                    for x in outliers:
                        if phase[row[x]] == (phase[x]+2) % p:
                            choices[x] = a
            if len(choices) == len(outliers):
                feasible[lag,j] = choices
        assert (lag,lag) in feasible

    target, actual, word = 0, states.copy(), []
    phases_used = []
    while any(phase[x] != target for x in actual):
        L = max((target-phase[x]) % p for x in actual)
        start = len(word)
        before = len(actual)
        count = 0
        while any((target-phase[x]) % p == L for x in actual):
            while (L,target) not in feasible:
                actual = apply(actual,rows["a"])
                target = (target+1) % p
                word.append("a")
            marked = [x for x in actual if (target-phase[x]) % p == L]
            letter = feasible[L,target][min(marked)]
            word.append(letter)
            actual = apply(actual,rows[letter])
            target = (target+1) % p
            assert sum((target-phase[x]) % p == L for x in actual) < len(marked)
            assert all((target-phase[x]) % p <= L for x in actual)
            count += 1
        assert count <= 3
        phases_used.append([L,count,len(word)-start,before,len(actual)])
    assert actual == replay(states,word,rows)
    assert len(word) <= 3*p*(p-1)
    prefix = ["F"] + (["a"]*(p-2) + ["F"])*(p-2)
    assert len(prefix) == (p-1)*(p-2)+1
    pair = replay(states,prefix,rows)
    assert pair == {4,5}
    tail = ["a"]*(p-3) + ["e","v"]
    assert replay(pair,tail,rows) == {2}
    assert len(tail) == p-1
    if p <= 9:
        opt = shortest(p,states,rows)
        assert opt == len(prefix+tail) == (p-1)**2+1
    else:
        opt = None
    return dict(p=p,r=2*p+1,first_word=word,moving_end=sorted(actual),
                moving_cuts=phases_used,phase_word=prefix,
                pair_suffix=tail,reset=2,opt=opt)


def fixed_sets_check():
    tries = 0
    for p in (5,7,9):
        rows = rows_for(p)
        r = 2*p+1
        for b in (1,2,3):
            L = min((p-1)//(2*b),3)
            candidates = {tuple(range(r))}
            blocks = list(map(set,combinations(range(r),b)))
            for _ in range(L):
                candidates = {tuple(row[y] for y in w) for w in candidates for row in rows.values()}
                for w in candidates:
                    assert all(not apply(B,w) <= B for B in blocks)
                tries += len(candidates)*len(blocks)
    return tries


if __name__ == "__main__":
    print("bounded short word / fixed set failures:", fixed_sets_check())
    for p in (5,6,7,8,9,15,31,63):
        result = check(p)
        print("states, moving gate ticks, two-track exact threshold, exact if tested:",
              result["r"],len(result["first_word"]),
              len(result["phase_word"])+len(result["pair_suffix"]),result["opt"])
        if p == 9:
            saved = Path(__file__).with_name("moving_phase_19.json")
            if saved.exists():
                assert json.loads(saved.read_text()) == result

