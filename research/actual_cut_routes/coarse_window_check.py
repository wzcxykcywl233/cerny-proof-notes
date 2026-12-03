"""Verify raw mass, pair separation, dual flags, and positive lifting on two examples."""
from collections import Counter
from two_sided_window_check import earliest, flags, minus, push


def stages(r, e, across):
    # Every control preserves the two equal blocks. Two inspections at
    # different positions along a single physical chain have distinct purposes.
    color = tuple(range(r)) + (0,) * e
    half = r // 2
    control = tuple((x+half)%r for x in color)
    within = tuple((1 if x==0 else 0 if x==1 else x) for x in color)
    advance = list(range(r+e))
    advance[0] = r
    for x in range(r,r+e-1):
        advance[x] = x+1
    inner, outer = list(color), list(color)
    inner[r+e-3] = 1
    outer[-1] = across
    return color, [color,control,within,tuple(advance),tuple(inner),tuple(outer)]


def run():
    r, e = 4, 50
    for blocks, target_d in ((tuple(range(r)), e-1), ((0,0,1,1), e+1)):
        color, raw = stages(r,e,2)
        d, losses, split = earliest(r,color,raw,blocks,True)
        assert d == target_d
        levels, reverse, windows = flags(r,color,raw,blocks,d,6)
        assert levels[0] == r-len(set(blocks)) and windows
        assert all(len([x for x in row if x])==2 for row in losses)
        print("blocks",blocks,"D",d,"initial paid dimension",levels[0],"q",reverse,
              "windows",windows,"masses",sorted(losses),"split pairs",sorted(split))
    # Every representative retains its colour through one letter. The two
    # shadows then induce an actual singular return which preserves total
    # mass on each block while separating points of a formerly paid block.
    color = (0,1,2,3,0,2)
    visit = (4,1,5,3,4,5)
    fire = (0,1,2,3,2,1)
    inner = (0,1,2,3,1,2)
    raw = [color, visit, fire, inner, (2,3,0,1,2,0), (1,0,2,3,1,2)]
    blocks = (0,0,1,1)
    d, _, separated = earliest(4,color,raw,blocks,True)
    assert d==2 and separated
    h = tuple(color[fire[visit[x]]] for x in range(4))
    s = {i: 1 for i in range(4)}
    delta_h = minus(push(s,h),s)
    assert not push(delta_h,blocks) and delta_h
    # Actual return w has defect 0 -> 1. Then Delta_(wh) - Delta_h
    # is a cross-block unit root; -Delta_h is also a paid internal root.
    w = tuple(color[inner[visit[x]]] for x in range(4))
    delta_w = minus(push(s,w),s)
    assert delta_w == {0:-1,1:1}
    wh = tuple(h[w[x]] for x in range(4))
    assert minus(minus(push(s,wh),s),delta_h) == push(delta_w,h)
    swap = raw[-1]
    w_swap = tuple(swap[w[x]] for x in range(4))
    assert minus(push(s,w_swap),s) == {i:-x for i,x in delta_h.items()}
    paid = Counter(minus(push(s,wh),s))
    paid.update(minus(push(s,w_swap),s))
    assert {i:x for i,x in paid.items() if x} == {1:1,2:-1}
    print("split-only singular return",h,"fine defect",delta_h,"actual positive sum",dict(+paid),dict(-paid))


if __name__=="__main__":
    run()
