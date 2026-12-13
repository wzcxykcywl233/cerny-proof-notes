#!/usr/bin/env python3
"""Independent arithmetic check of the displayed rank-eleven budgets.
This checks parameter ranges, not graphs or automata. Lean proves the implications.
"""

def quotes(q, n, d):
    # Top-level split from strongBelow90 and strongBelow91.
    if d > (n-11)//2 + 1:
        yield 'late', 91*n - 478
        return
    if q == 89:
        yield 'palette (graph premise)', 36*d + 82*n - 386
    elif q == 90:
        yield 'affine', 37*d + 85*n - 396
    if n < 80:
        return
    if d > (n-11)//3 + 1:
        yield 'middle', (441*n - 2285)//5
        return
    k = d - 1
    ell = n - 11 - 3*k + 1
    if q == 89 and 0 <= ell < d:
        yield 'three (14)', 35*d + 80*n - 375 + 14*(ell+1)
    if q == 90 and n >= 87:
        if d > (n-11)//4 + 1:
            if 0 <= ell < d:
                yield 'three (16)', 35*d + 80*n - 375 + 16*(ell+1)
        else:
            ell = n - 11 - 4*k + 1
            if 0 <= ell < d:
                yield 'four', 36*d + 84*n - 397 + 7*(ell+1)


def check(q):
    by_method = {}
    for n in range(11, q+1):
        cap = (q-1)**2 - int(n < q)
        for d in range(n-10+1):
            for method, fee in quotes(q, n, d):
                if fee <= cap:
                    if n == q:
                        by_method.setdefault(method, []).append((d, fee))
                    break
            else:
                raise ValueError((q, n, d, cap))
    print('threshold', q, 'square', (q-1)**2)
    for method, entries in by_method.items():
        print(method, 'd', entries[0][0], 'to', entries[-1][0], 'max', max(v for _, v in entries))


if __name__ == '__main__':
    check(90)
    check(89)
    assert 35*29 + 80*95 - 375 + 14*2 == 8268
    assert 36*30 + 25*80 + 60*100 - 330 == 8750
    for h in range(1, 201):
        r, p = 2*h+2, (h+1)//2
        assert r <= 2*(2*p+3)-3
        assert sum(2*i+2 for i in range(p,h)) == (h-p)*(h+p+1)
