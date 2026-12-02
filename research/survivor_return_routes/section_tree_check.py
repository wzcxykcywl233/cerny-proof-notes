"""Execute the forward path using raw singular letters, including every routing move."""


def walk(a,b):
    return list(range(a,b)) if a <= b else list(range(a-1,b-1,-1))


def swap(a,b):
    path = walk(a,b)
    return path+path[:-1][::-1]


def family(s):
    # Raw labels 0,...,s-2 exchange adjacent positions and project to layer 0.
    core = list(range(2*s))
    park = [2*s,2*s+1]
    rows = []
    for edge in range(s-1):
        rows.append([2*(2*edge+1-i//2) if i//2 in (edge,edge+1) else 2*(i//2)
                     for i in core]+park)
    proj = len(rows)
    rows.append([2*(i//2) for i in core]+park)
    upper = len(rows)
    rows.append([2*(i//2)+1 for i in core]+park)
    ret = len(rows)
    rv = [4*(i//4) for i in core]+[2,2]
    rows.append(rv)
    leave = len(rows)
    out = rv[:]
    out[1],out[3] = park
    rows.append(out)
    return rows,proj,upper,ret,leave


def execute(points,word,rows):
    points = set(points)
    for letter in word:
        points = {rows[letter][q] for q in points}
    return points


def check(s):
    rows,proj,upper,ret,leave = family(s)
    assert min(map(lambda row:len(set(row)), rows)) >= s//2
    physical = set(range(2*s+2))
    park = {2*s,2*s+1}
    d = set(range(0,2*s,2))
    r = [ret,proj]
    t = [upper,leave,proj]
    j, = execute(park,r,rows)
    image = execute(d,r,rows)
    z = max(image)
    # First pair of the return's kernel. Moving the first token may move the second.
    x,y = 0,2
    g1 = swap(j//2,x//2)
    z1, = execute({z},g1,rows)
    g = g1+swap(z1//2,y//2)
    b = r+g+r
    joint, = execute(park,b,rows)
    partner = next(v for v in d if execute({v},b,rows) == {joint})
    word = [proj]+b
    live = execute(physical,word,rows)
    c = len(execute(d,b,rows))
    assert live <= d and len(live) <= c
    rounds = 0
    while len(live)>1:
        previous = len(live)
        point = min(live)
        block = walk(point//2,0)+t
        middle = execute(live,block,rows)
        assert middle & park
        if middle & d:
            point = min(middle & d)
            block += walk(point//2,partner//2)
        block += b
        live = execute(live,block,rows)
        assert live <= d and len(live)<previous
        word += block
        rounds += 1
    cap = 1+c*len(b)+(c-1)*(len(t)+2*(s-1))
    assert rounds <= c-1 and len(word)<=cap and execute(physical,word,rows)==live
    print("N=%d smallest letter rank=%d first survivors=%d rounds=%d raw length=%d cap=%d"
          % (2*s+2,s//2,c,rounds,len(word),cap))


if __name__ == "__main__":
    for s in (16,32,100,200):
        check(s)
