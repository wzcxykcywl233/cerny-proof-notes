"""Verify exact physical uniformization and replay reset words. Python's standard library only."""
from collections import Counter, deque
from fractions import Fraction
from itertools import product


def rotations(sizes):
    shifts = Counter({0: 1})
    for size in sizes:
        new = Counter()
        for old, multiplicity in shifts.items():
            for step in range(size):
                new[old + step] += multiplicity
        shifts = new
    return shifts


def raw_table(sizes, crossing, height):
    """Each of three cyclic components has one tail of the specified height."""
    r = sum(sizes)
    n = r + 3 * height
    offsets = [0, sizes[0], sizes[0] + sizes[1]]
    a = [0] * n
    b = [0] * n
    gate = list(range(n))
    for i, (s, start) in enumerate(zip(sizes, offsets)):
        tip = r + i * height + height - 1
        next_i = (i + 1) % 3
        next_tip = r + next_i * height + height - 1
        for phase in range(s):
            a[start + phase] = start + ((phase + 1) % s)
            # Choose non-bijective raw outputs; periodically send a phase into a deep tail.
            if phase < crossing:
                b[start + phase] = next_tip if phase < 2 else offsets[next_i] + 1
            else:
                b[start + phase] = tip if phase % 2 else start
            if phase == 0:
                gate[start] = start + 1
        for j in range(height):
            x = r + i * height + j
            a[x] = start if j == 0 else x - 1
            b[x] = next_tip
    gate[offsets[1]] = 0
    gate[offsets[2]] = 0
    return [a, b, gate]


def step_images(rows, s, word):
    for a in word:
        s = frozenset(rows[a][i] for i in s)
    return s


def macro_rows(rows, start, support, scale):
    """Distribution of a single physical rotation block, optionally preceded by raw b."""
    data = Counter()
    for shift, coefficient in support.items():
        x = start
        for _ in range(shift):
            x = rows[0][x]
        data[x] += Fraction(coefficient, scale)
    return data


def powers_of_menu(rows, h, sizes, coefficients):
    n = len(rows[0])
    r = sum(sizes)
    support = {h+k: v for k,v in rotations(sizes).items()}
    scale = sum(support.values())
    menus = [macro_rows(rows, i, support, scale) for i in range(n)]
    target = Counter({i: Fraction(1,r) for i in range(r)})
    for start in range(n):
        current = menus[start].copy()
        total = Counter()
        for j, coefficient in enumerate(coefficients):
            for y, prob in current.items():
                total[y] += coefficient * prob
            if j == len(coefficients)-1:
                break
            nxt = Counter()
            for y, prob in current.items():
                for z, prob2 in menus[rows[1][y]].items():
                    nxt[z] += prob * prob2
            current = nxt
        assert all(total[y] == target[y] * sum(coefficients) for y in range(n))
    return support


def verify_reset(rows, h, sizes, support, coefficients):
    """Find core growth by a true prefix of length <=N−1 and a uniformizer outcome.

    Prefix BFS explores all raw inverse images of the menu outcomes. The origin records an
    exact menu word. Each segment is retained and the final physical input is replayed.
    """
    n = len(rows[0])
    r = sum(sizes)
    core = (1<<r)-1
    def pull(s,row):
        return sum(1<<i for i,j in enumerate(row) if s>>j&1)
    short_powers = {}
    for a in support:
        power = list(range(n))
        for _ in range(a):
            power = [rows[0][x] for x in power]
        short_powers[a] = power
    # Different words with the same state action need only one witness for the BFS.
    distinct = {}
    for degree, coefficient in enumerate(coefficients):
        if not coefficient:
            continue
        for shifts in product(support,repeat=degree+1):
            action = short_powers[shifts[0]]
            for t in shifts[1:]:
                ar = short_powers[t]
                action = [ar[rows[1][x]] for x in action]
            key = tuple(action)
            if key not in distinct:
                w = [0]*shifts[0]
                for t in shifts[1:]:
                    w.append(1);w.extend([0]*t)
                distinct[key] = tuple(w)
    max_word = 0
    for target in range(r):
        s=1<<target
        total = []
        while s&core!=core:
            before = bin(s&core).count('1')
            q=deque()
            seen=set()
            for action,w in distinct.items():
                t=pull(s,action)
                if t not in seen:
                    seen.add(t)
                    q.append((t,w,0))
            while q:
                t,w,d=q.popleft()
                if bin(t&core).count('1')>before:
                    assert pull_word(s,reversed(w),rows,pull)==t
                    s=t
                    total=list(w)+total
                    break
                if d<n-1:
                    for a,row in enumerate(rows):
                        u=pull(t,row)
                        if u not in seen:
                            seen.add(u)
                            q.append((u,(a,)+w,d+1))
            else:
                raise AssertionError('failed to grow genuine core coverage')
        total=[0]*h+total
        assert step_images(rows,range(n),total)=={target}
        max_word=max(len(total),max_word)
    return max_word


def pull_word(s, letters, rows, pull):
    for a in letters:
        s=pull(s,rows[a])
    return s


def verify(sizes, crossing, coefficients, h):
    rows=raw_table(sizes,crossing,h)
    support=powers_of_menu(rows,h,sizes,coefficients)
    m=verify_reset(rows,h,sizes,support,coefficients)
    print('core sizes',sizes,'height',h,'states',len(rows[0]),'incoming distribution verified;',
          'max constructed reset over core targets',m)


if __name__=='__main__':
    # P=(I+3 cycle)/4, nontrivial polynomial x²+x/4+7/16.
    verify([4,4,4],3,[7,4,16],3)
    # Non-bistochastic example, r=(3,4,5); two inputs in each ring go to the next.
    # Minimal quadratic x²−13x/30+7/30 has negative linear coefficient.
    verify([3,4,5],2,[91,41,0,900],4)
