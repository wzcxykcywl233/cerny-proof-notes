"""Two physical periods force a long wait for a transitive permutation menu."""
def table(period, shift, a_size, b_size):
    if period<3 or not 0<=shift<=period-2 or min(a_size,b_size)<1:
        raise ValueError("invalid period, pulse shift, or rail size")
    r = a_size+b_size
    left = [0]+list(range(r,r+period-1))
    right = [a_size]+list(range(r+period-1,r+2*period-1))
    n = r+2*period-1
    f = list(range(r))+[0]*(period-1)+[a_size]*period
    phase = period-1-shift
    f[left[phase]] = a_size
    f[right[phase]] = 0
    advance = list(range(n))
    for cycle in (left,right):
        for x,y in zip(cycle,cycle[1:]+cycle[:1]):
            advance[x] = y
    p = [((y+1)%a_size if y<a_size else y) for y in f]
    q = [(a_size+(y-a_size+1)%b_size if y>=a_size else y) for y in f]
    return {"entry":"f","letters":{"f":f,"left":p,"right":q,"advance":advance}}
