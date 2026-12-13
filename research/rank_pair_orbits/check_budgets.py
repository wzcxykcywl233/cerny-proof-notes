#!/usr/bin/env python3
"""Independent integer recurrence audit. No enumeration of automata."""
from math import ceil

def audit(n, d, budget, level):
    def closed(t, m):
        return 30*d + 10*(m+1) + 65*n - 265 - 18*t
    def nine(t, H):
        return 46*d + 60*n + 26*H - 155 - 19*t
    def easy(h):
        return 33*d + 73*n - 298 - 19*h
    k = d-1
    values = []
    have = {0}
    def gate(t, h, m, l, H=0):
        assert t in have and t <= 6 and h+3 <= d and l+h+2 <= d
        assert l <= m <= k and d+1 <= 2*(m+1)
        L = n-10-h
        assert 2*k+1 <= L and n+2 < L+k+11 and n+l+1 < L+k+11
        values.append(closed(t, m))
        if H and n >= 11+3*m+k+l:
            assert m <= H and 2*H+1 <= L and n < 11+3*m+l+L-H-1
            assert n < 11+2*m+l+2*H
            values.append(nine(t, H))
        else:
            assert n < 11+3*m+k+l
        have.add(h)
    if easy(0) <= budget:
        # A direct ten-set price suffices. Some Lean branches use a smaller test instead.
        return easy(0)
    if level == 76:
        if d <= 16:
            h,l,H = [(2,8,25),(3,8,23),(5,7,22),(7,6,20),(9,5,18)][d-12]
            gate(0,h,k,l,H)
        else:
            gate(0,4,14,11)
            h = 12 if d==17 else d-3
            gate(4,h,min(17,k),3 if d==17 else 1)
    elif level == 75:
        if d <= 14:
            h,l,H = [(2,6,21),(4,5,20),(6,4,20),(7,4,19),(9,3,17 if n<=73 else 18)][d-10]
            gate(0,h,k,l,H)
        else:
            gate(0,4,14,9)
            if d <= 17:
                h,l,H = [(11,2,18),(13,1,17),(14,1,0)][d-15]
                gate(4,h,k,l,H)
            else:
                h = 2*d-20
                L = n-10-h
                assert 17 <= k <= L-18 and n < 11+2*k+L-18 and n < 11+4*17
                values += [closed(4,k),closed(4,17)]
    elif level == 74:
        assert n == 74
        if d <= 9:
            h = [1,3,4][d-7]
            L,H = 64-h,31-k
            assert n+4 < L+k+11 and n < 11+2*k+3+2*H
            assert k+H+1 <= L
            assert n < 11+4*k+64-4*k
            if k == 6:
                assert 39+23+1 <= L and 40+22+1 <= L
                assert n < 11+3*k+2*23 and n < 11+4*k+2*(22-k)+(39-22)
            else:
                assert 64-4*k+23+1 <= L and n < 11+3*k+2*23
            values += [closed(0,k),nine(0,H)]
        elif d <= 16:
            rows = SMALL[d-10]
            for row in rows:
                gate(*row)
            h = rows[-1][1]
            if d >= 13:
                t,h,m = h,2*d-(15 if d<=15 else 16),12 if d<=15 else 13
                H,L = 32-m,64-h
                assert h+m < 2*k and k <= L-m-1 and m <= k
                assert m <= H and 2*H+1 <= L and n < 11+3*m+L-H-1 and n < 11+2*m+2*H
                values += [closed(min(t,6),k),nine(t,H)]
        else:
            gate(0,4,14 if d<=19 else 33-d,11)
            gate(4,6,14,9)
            h,m = 2*d-16,13
            L = 64-h
            assert m <= 16 <= k <= L-m-1 and 30 <= L and h+m < 2*k
            assert n < 11+5*m and n < 11+4*16
            values += [closed(6,k),closed(6,m),closed(6,16)]
    values.append(easy(h))
    assert max(values) <= budget, (level,n,d,values,budget)
    return max(values)

SMALL = [[[0,6,9,2,22]],[[0,2,10,7,19],[2,8,10,1,22]],[[0,3,11,7,18],[3,9,11,1,21]],[[0,4,12,7,17]],[[0,4,13,8,15],[4,7,13,5,17]],[[0,4,14,9,14],[4,9,14,4,16]],[[0,4,15,10,15],[4,10,15,4,15]]]
if __name__ == "__main__":
    for N in (78,77,76,75,74):
        cases = 0
        if N == 78:
            for d,h in [(17,2),(18,4),(19,5)]:
                assert 40*d+65*N-265 <= 5929
                assert 33*d+73*N-298-19*h <= 5929
                cases += 1
            print("78: three Thin budgets checked")
            continue
        margins = []
        for n in range(64, N+1):
            level = 76 if N>=76 else (74 if n==74 and N==74 else 75)
            budget = (N-1)**2-(N-n)
            for d in range((n-11)//3+2):
                inner = budget
                if level == 76:
                    inner = n+5549 if n <= 76 else 5776
                if level == 75:
                    inner = n+(5255 if n <= 73 else 5401)
                assert inner <= budget
                used = audit(n,d,inner,level)
                cases += 1
                margins.append((budget-used,n,d,used))
            assert 76*n-367 <= budget
            if n>=71:
                assert 74*n-371 <= budget
        print(f"{N}: {cases} short-depth budgets, tightest (slack,n,d,used) = {min(margins)}")
