"""Construct actual transition tables and enumerate their reachable-image graphs."""

from collections import deque


def pop(x):
    return bin(x).count('1')


def original(m):
    n = 2*m
    letters = []
    for i in range(n-1):
        perm = list(range(n))
        perm[i], perm[i+1] = perm[i+1], perm[i]
        letters.append(perm)
    letters.append([i+m if i<m else i for i in range(n)])
    return letters, (1<<m)-1


def decoder(m):
    n = 2*m
    width = (n-1).bit_length()
    ground = [(i,0,i>0,i<n-1) for i in range(n)]
    states = list(ground)
    index = {x:j for j,x in enumerate(states)}
    letters = [[],[],[]]
    def store(value):
        if value not in index:
            index[value] = len(states)
            states.append(value)
        return index[value]
    for i,phase,lower,upper in states:
        shift = width-1-phase
        for bit in (0,1):
            low_matches = lower and ((i-1)>>shift)&1 == bit
            high_matches = upper and (i>>shift)&1 == bit
            if phase+1 == width:
                label = i-int(low_matches)+int(high_matches)
                after = ground[label]
            else:
                after = (i,phase+1,low_matches,high_matches)
            letters[bit].append(store(after))
        letters[2].append(index[ground[i+m if i<m else i]])
    return letters, (1<<m)-1, width


def binary(letters, target):
    n = len(letters[0])
    select = [3*q+min(2,i+1) for q in range(n) for i in range(3)]
    execute = [3*letters[i][q] for q in range(n) for i in range(3)]
    lifted = sum(1<<(3*q) for q in range(n) if target>>q&1)
    return [select,execute], lifted


def map_mask(mask, action):
    out = 0
    while mask:
        bit = mask & -mask
        out |= 1 << action[bit.bit_length()-1]
        mask -= bit
    return out


def connected(letters):
    n = len(letters[0])
    for backward in (False, True):
        arcs = [[] for _ in range(n)]
        for op in letters:
            for x,y in enumerate(op):
                if backward:
                    arcs[y].append(x)
                else:
                    arcs[x].append(y)
        seen = {0}
        work = [0]
        for x in work:
            for y in arcs[x]:
                if y not in seen:
                    seen.add(y)
                    work.append(y)
        assert len(seen)==n


def all_source_images(letters, target):
    connected(letters)
    n = len(letters[0])
    initial = (1<<n)-1
    images = [initial]
    index = {initial:0}
    previous = [[]]
    for i,image in enumerate(images):
        for op in letters:
            after = map_mask(image,op)
            j = index.get(after)
            if j is None:
                j = len(images)
                index[after] = j
                images.append(after)
                previous.append([])
            previous[j].append(i)
    assert target in index and any(pop(x)==1 for x in images)
    ends = [i for i,x in enumerate(images) if x & ~target == 0]
    dist = {i:0 for i in ends}
    for j in ends:
        for i in previous[j]:
            if i not in dist:
                dist[i] = dist[j]+1
                ends.append(i)
    m = pop(target)
    answers = [(dist[i],x) for i,x in enumerate(images) if pop(x)>m and i in dist]
    return len(images), min(answers)[0]


def shortest_basic_extension(letters,target):
    pending = deque([(target,0)])
    seen = {target}
    while pending:
        subset,d = pending.popleft()
        for op in letters:
            back = sum(1<<x for x,y in enumerate(op) if subset>>y&1)
            if pop(back)>pop(target):
                return d+1
            if back not in seen:
                seen.add(back)
                pending.append((back,d+1))
    raise AssertionError('target never expands')


def check(m):
    raw,target = original(m)
    count,exact = all_source_images(raw,target)
    basic = shortest_basic_extension(raw,target)
    k=m//2+1
    assert 1+k*(k+1)//2<=basic<=1+k*k
    assert 1+m*(m+1)//2<=exact<=1+m*m
    tri,st,d = decoder(m)
    binary_letters,sb = binary(tri,st)
    for name,ops,s in [('raw',raw,target),('ternary',tri,st),('binary',binary_letters,sb)]:
        count,ext=all_source_images(ops,s)
        bound=1+(1 if name=='raw' else d)*m*(m+1)//2
        assert ext>=bound
        if name != 'binary':
            assert ext == (1 if name == 'raw' else d)*m*(m+1)//2 + m
        print(f'm={m} {name:7s} states={len(ops[0]):3d} images={count:5d} shortest={ext:3d} bound={bound:3d}',flush=True)


if __name__=='__main__':
    for half in range(2,7):
        check(half)
