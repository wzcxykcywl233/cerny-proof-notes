"""Build actual block return alphabets and replay, including globally high-defect rows."""
from collections import deque
from random import Random

def walk(rows, points, word):
    states = set(points)
    for letter in word:
        states = {rows[letter][x] for x in states}
    return frozenset(states)

def route(rows, initial, goal):
    initial = frozenset(initial)
    parents = {initial: None}
    queue = deque([initial])
    while queue:
        state = queue.popleft()
        if goal(state):
            result = []
            while parents[state] is not None:
                state, letter = parents[state]
                result.append(letter)
            return result[::-1]
        for letter,row in enumerate(rows):
            target = frozenset(row[x] for x in state)
            if target not in parents:
                parents[target] = state, letter
                queue.append(target)
    return None

def check(d,b,seed):
    n=d*b
    rng=Random(seed)
    phase=range(b)
    rows=[[(i//b+1)%d*b+i%b for i in range(n)],
          [i//b*b+(i%b+1)%b for i in range(n)]]
    for _ in range(2):
        row=[]
        for i in range(d):
            j=rng.randrange(d)
            perm=list(phase)
            rng.shuffle(perm)
            if rng.randrange(5):perm[-1]=perm[0]
            row.extend(b*j+x for x in perm)
        rows.append(row)
    quot=[[row[i*b]//b for i in range(d)] for row in rows]
    enter=route(quot,range(d),lambda S:len(S)==1)
    if enter is None:return None
    end,=walk(quot,range(d),enter)
    enter.extend([0]*((-end)%d))
    macros=[]
    for i in range(d):
        macros.append([0]*(i+((-i)%d)))
        for z,row in enumerate(quot):
            macros.append([0]*i+[z]+[0]*((-row[i])%d))
    returns=[]
    for word in macros:
        row=[next(iter(walk(rows,[i],word))) for i in phase]
        assert max(row)<b and len(set(row))>=b-1
        returns.append(row)
    for i in phase:
        assert route([r for r in returns if len(set(r))==b],[0],lambda S:S=={i}) is not None
    local=route(returns,phase,lambda S:len(S)==1)
    total=route(rows,range(n),lambda S:len(S)==1)
    assert (local is None)==(total is None)
    if local is None:return None
    complete=enter+[a for z in local for a in macros[z]]
    assert len(walk(rows,range(n),complete))==1
    assert len(total)<=len(complete)<=len(enter)+(2*d-1)*len(local)
    assert len(complete)<=(d**3-d)//6+d-1+(2*d-1)*(2*b*b-7*b+7)
    return len(complete),min(len(set(row)) for row in rows)

if __name__=='__main__':
    for d,b in [(2,3),(4,3),(6,3),(7,4),(9,3)]:
        data=[check(d,b,seed) for seed in range(50)]
        good=[v for v in data if v is not None]
        assert good
        print(d,b,len(good),max(v[0] for v in good),min(v[1] for v in good))
