"""Construct one forward word, then replay it on all physical states."""
from collections import Counter, deque
from itertools import product


def path(x, target, moves):
    q = deque([x])
    parent = {x: None}
    while q:
        v = q.popleft()
        if v == target:
            seq = []
            while parent[v] is not None:
                v, label = parent[v]
                seq.append(label)
            return seq[::-1]
        for label, row in enumerate(moves):
            y = row[v]
            if y not in parent:
                parent[y] = v, label
                q.append(y)
    raise AssertionError("target must be accessible")


def image(s, word, rows):
    for letter in word:
        s = {rows[letter][x] for x in s}
    return s


def profile(theta, j):
    p = len(theta)
    orbit = list(range(p))
    h = 0
    while orbit[j] not in {orbit[y] for y in theta}:
        orbit = [theta[y] for y in orbit]
        h += 1
    c = len({orbit[y] for y in theta})
    return h, c


def check(k, m):
    d = 2 ** k
    p = d * m
    core = set(range(p))
    park = {p, p + 1}
    full = core | park
    # The input names the representative state (x,z) by x*m+z.
    coords = list(product(range(d), range(m)))
    rot = [((x + 1) % d) * m + z for x, z in coords]
    moves = [rot + sorted(park)]
    for i in range(m - 1):
        swap = [x * m + (2*i + 1 - z if z in (i, i+1) else z) for x,z in coords]
        moves.append(swap + sorted(park))
    theta = [(2*x % d)*m + z for x,z in coords]
    j = m
    v = len(moves)
    t = v + 1
    rows = moves + [theta + [j, j], [p] + list(range(1,p)) + [0,0],
                    [p+1] + list(range(1,p)) + [0,0]]
    h, c = profile(theta, j)
    assert h == k and c == m
    powers = list(range(p))
    for _ in range(h + 1):
        assert len(set(Counter(powers).values())) == 1
        powers = [theta[y] for y in powers]
    gate = [v] * (h + 1)
    join = next(x for x in core if image({x,p},gate,rows) == image({p},gate,rows))
    route = gate[:]
    xset = image(full, route, rows)
    assert len(xset) == c
    rounds = 0
    while len(xset) > 1:
        old = len(xset)
        launch = path(min(xset),0,moves) + [t]
        xset = image(xset, launch, rows)
        route += launch
        assert xset & park
        if not xset & core:
            route += [v]
            xset = image(xset, [v], rows)
        else:
            finish = path(min(xset & core),join,moves) + gate
            xset = image(xset, finish, rows)
            route += finish
        assert xset <= core and len(xset) < old
        rounds += 1
    assert len(image(full,route,rows)) == 1 and rounds <= c-1
    assert route.count(v) <= c*(h+1) <= p
    print(f"N={p+2} wait={h} first_survivors={c} gates={route.count(v)} "
          f"exits={route.count(t)} length={len(route)}")


if __name__ == "__main__":
    for k,m in [(1,2), (2,5), (4,16), (5,64)]:
        check(k,m)
    for a in (1,3,15,100):
        theta = list(range(1,a+1)) + [a] + list(range(a+1,2*a+1))
        assert profile(theta,0) == (a,a+1)

