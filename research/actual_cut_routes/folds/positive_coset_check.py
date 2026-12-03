"""Checks the nonabelian cut inequality and reconstructs all affine translation choices."""
from itertools import permutations
from metabelian_check import mul, inv, read


def dihedral(m):
    return sorted({tuple((a * i + b) % m for i in range(m)) for a in (1, -1) for b in range(m)})


def quaternion():
    # Signed basis ±1, ±i, ±j, ±k. A word acts here by right multiplication.
    def product(x, y):
        sx, a, sy, b = x // 4, x % 4, y // 4, y % 4
        sign = sx ^ sy
        if a == 0 or b == 0:
            z = a | b
        elif a == b:
            z = 0
            sign ^= 1
        else:
            z = 6 - a - b
            if (a, b) not in ((1, 2), (2, 3), (3, 1)):
                sign ^= 1
        return sign * 4 + z
    return [tuple(product(x, y) for x in range(8)) for y in range(8)]


def check_cut(group):
    index = {g: i for i, g in enumerate(group)}
    n = len(group)
    right = [tuple(index[mul(g, t)] for g in group) for t in group]
    exact = 0
    for S in range(1, (1 << n) - 1):
        translates = [sum(1 << j for i, j in enumerate(row) if S >> i & 1) for row in right]
        h = translates.count(S)
        for T in translates:
            if T != S:
                gain = bin(T & ~S).count("1")
                assert gain >= h
                exact += gain == h
    return exact


def char_two(d):
    n = 1 << d
    identity = tuple(range(n))
    # The coordinate rotation and elementary transvection generate GL(d,2),
    # since cyclic conjugates supply elementary row operations around a cycle.
    rot = tuple((x * 2) % n + (x >> (d - 1)) for x in identity)
    shear = tuple(x ^ ((x >> 1) & 1) for x in identity)
    rows = [rot, tuple(x ^ 1 for x in rot), shear]
    base = identity
    choices = {0: ()}
    for dimension in range(d):
        options = [(base, ())]
        seen = {base}
        found = False
        for depth in range(dimension + 1):
            nxt = []
            for g, u in options:
                # Relative displacement of the second option vs the first, read
                # as a left factor on the original physical configuration.
                preferred = mul(g, rows[0])
                alternate = mul(g, rows[1])
                delta = mul(alternate, inv(preferred))
                offset = delta[0]
                assert all(delta[x] == x ^ offset for x in identity)
                if offset not in choices:
                    first = {s: w + u + (0,) for s, w in choices.items()}
                    first.update({s ^ offset: w + u + (1,) for s, w in choices.items()})
                    choices, base, found = first, preferred, True
                    break
                for i, a in enumerate(rows):
                    v = mul(g, a)
                    if v not in seen:
                        seen.add(v)
                        nxt.append((v, u + (i,)))
            if found:
                break
            options = nxt
        assert found and len(choices) == 1 << (1 + dimension)
    maximum = max(map(len, choices.values()))
    assert maximum <= d + d * (d - 1) // 2
    for offset, w in choices.items():
        g = read(rows, w, identity)
        assert all(g[x] == base[x ^ offset] for x in identity)
    return maximum


def main():
    for name, group in (("S3", list(permutations(range(3)))), ("D8", dihedral(4)),
                        ("Q8", quaternion()), ("D10", dihedral(5)), ("D12", dihedral(6))):
        print(name, "all subsets and right shifts pass, number attaining positive lower bound",
              check_cut(group))
    for d in (2, 3, 4, 5, 6, 7, 8):
        print("AGL over F2, dimension", d, "all points and all shifts checked; length", char_two(d))


if __name__ == "__main__":
    main()
