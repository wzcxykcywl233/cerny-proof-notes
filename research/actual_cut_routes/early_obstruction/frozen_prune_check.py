"""Replay simultaneous elimination in an actual balanced macro table."""
from balanced_face_check import compose


def run(m=16, h=4):
    assert m % 2 == 0 and h == 4 and m >= 6
    r = m * h
    # Raw balanced controls are all single within-block folds and a cyclic
    # block rotation. Their minimum rank is m; each fold can drop only one state.
    short = [-1] * r
    quota = [1] * (m // 2) + [2*h-1] * (m // 2)
    for i in range(m):
        target = (m-1) if i == m-2 else i
        short[i*h] = target
        quota[target] -= 1
    next_target = 0
    for i in range(r):
        if short[i] == -1:
            while quota[next_target] == 0:
                next_target += 1
            short[i] = next_target
            quota[next_target] -= 1
    assert not any(quota)
    # The new letter lands on one nominal representative in each block.
    short = tuple(h*y for y in short)
    counts = [short.count(h*j) for j in range(m)]
    light = [j for j in range(m) if counts[j] < h]
    mass = sum(counts[j] for j in light)
    deficit = sum(h-counts[j] for j in light)
    drop = (deficit+h-1)//h
    current = short
    for j in light:
        g = list(range(r))
        g[j*h] = j*h+1
        current = compose(g, current)
    assert len(set(current)) <= m-drop
    # This is genuinely a synchronizing original table. After a balanced
    # rank-m prefix onto the first points, the short letter acts on them as
    # m-2 -> m-1 and fixes the other block labels. A block rotation and
    # that unit fold are the standard synchronizing cyclic pair.
    assert all(short[i*h] == h*((m-1) if i==m-2 else i) for i in range(m))
    print(dict(r=r,m=m,h=h,full_balanced_prefix_cost=r-m,light_columns=len(light),
               light_mass=mass,positive_deficit=deficit,guaranteed_drop=drop,
               actual_drop=m-len(set(current)),actual_prefix_price=len(light)))


if __name__ == '__main__':
    for m in [6,8,16,32]:
        run(m)
