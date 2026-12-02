"""All-image tests for the fixed-alphabet obstruction; default uses small raw tables."""
from collections import deque
import argparse


def image(row, mask):
    result = 0
    while mask:
        bit = mask & -mask
        result |= 1 << row[bit.bit_length()-1]
        mask ^= bit
    return result


def count(s):
    return bin(s).count("1")


def graph(rows):
    full = (1 << len(rows[0]))-1
    masks, rank, ids, edges = [full], [count(full)], {full: 0}, []
    for mask in masks:
        children = []
        for row in rows:
            child = image(row, mask)
            if child not in ids:
                ids[child] = len(masks)
                masks.append(child)
                rank.append(count(child))
            children.append(ids[child])
        edges.append(children)
    return masks, rank, ids, edges


def costs(rows, target):
    masks, rank, ids, edges = graph(rows)
    assert target in ids and min(rank)==1
    assert all(len(row)==len(rows[0]) for row in rows)
    q = deque(i for i,r in enumerate(rank) if r>count(target))
    dist = {i:0 for i in q}
    parent = {}
    while q:
        state = q.popleft()
        if masks[state] & ~target == 0:
            result = dist[state]
            end = masks[state]
            letters = []
            while state in parent:
                state, letter = parent[state]
                letters.append(letter)
            orig = masks[state]
            assert count(orig)>count(target)
            for l in reversed(letters):
                orig = image(rows[l],orig)
            assert orig==end
            return len(masks), result
        for l,child in enumerate(edges[state]):
            if child not in dist:
                dist[child] = dist[state]+1
                parent[child] = state,l
                q.append(child)
    raise AssertionError("target not reachable from bigger image")


def compare(m):
    span = 2*m-1
    bits = (span-1).bit_length()

    def canon(i):
        return (i,0,i>0,i<span)

    def digit(state, value):
        i,t,left,right = state
        left = left and ((i-1) >> (bits-1-t) & 1)==value
        right = right and (i >> (bits-1-t) & 1)==value
        if t+1<bits:
            return i,t+1,left,right
        assert not (left and right)
        return canon(i - int(left) + int(right))

    names = [canon(i) for i in range(2*m)]
    ids = {st:i for i,st in enumerate(names)}
    rows = [[],[],[]]
    for st in names:
        children = [digit(st,0), digit(st,1), canon(min(st[0],m-1))]
        for row,ch in zip(rows,children):
            if ch not in ids:
                ids[ch] = len(ids)
                names.append(ch)
            row.append(ids[ch])
    target = sum(1 << j for j in range(m,2*m))
    return bits,names,rows,target


def binary(rows):
    n = len(rows[0])
    return [[3*i+(j+1)%3 for i in range(n) for j in range(3)],
            [3*rows[j][i] for i in range(n) for j in range(3)]]


def sc(rows):
    assert all(len(r)==len(rows[0]) for r in rows)
    inverse = [[] for _ in rows[0]]
    for r in rows:
        for x,y in enumerate(r):
            inverse[y].append(x)
    for adjacency in (list(zip(*rows)),inverse):
        known = {0}
        stack = [0]
        while stack:
            for y in adjacency[stack.pop()]:
                if y not in known:
                    known.add(y)
                    stack.append(y)
        assert len(known)==len(rows[0])


def verify(m, do_binary=True):
    bits, names, three, target = compare(m)
    sc(three)
    assert len(names)<=8*m*bits
    cov3,d3 = costs(three,target)
    lo = 1+(m*(m+1)//2-1)*bits
    assert d3>=lo
    if not do_binary:
        return len(names),cov3,d3,lo
    two = binary(three)
    sc(two)
    target2 = sum(1 << (3*i) for i in range(m,2*m))
    cov2,d2 = costs(two,target2)
    assert d2>=d3
    return len(names),cov3,d3,len(two[0]),cov2,d2,lo


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-m",type=int,default=4)
    args = parser.parse_args()
    for m in range(2,args.max_m+1):
        print("m n3 images3 e3 n2 images2 e2 lower",m,*verify(m),flush=True)
