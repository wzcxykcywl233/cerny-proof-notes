"""Check mandatory single-menu layer words, by labelled shortest paths and raw replay."""
from collections import deque
from itertools import combinations_with_replacement
from pathlib import Path
import argparse
import sys

def verify_parameter(ell, h, table):
    m = h * ell
    rows = table(ell, h)
    r = m + ell
    B = {1, r - 1}
    states = list(combinations_with_replacement(range(r), 2))
    index = {q: i for i, q in enumerate(states)}
    transitions = [[index[tuple(sorted((a[x], a[y])))] for a in rows] for x,y in states]
    by_source = {}

    def shortest(source, target):
        if source not in by_source:
            root = index[source]
            dist = [-1] * len(states)
            count = [0] * len(states)
            dist[root], count[root] = 0, 1
            todo = deque([root])
            while todo:
                x = todo.popleft()
                if dist[x] >= m + 2:
                    break
                for y in transitions[x]:
                    if dist[y] < 0:
                        dist[y] = dist[x] + 1
                        todo.append(y)
                    if dist[y] == dist[x] + 1:
                        count[y] = min(2, count[y] + count[x])
            by_source[source] = dist, count
        j = index[target]
        return tuple(a[j] for a in by_source[source])

    def apply(x, word):
        for a in word:
            x = rows[a][x]
        return x

    words = {}
    for j in range(2, m):
        i = m - j
        word = (1,) + (0,) * i + (1,) + (0,) * j
        if j == 2:
            src, dst = (0, 2), (2, m + 2)
        elif i % ell == ell - 1:
            src, dst = (0, j+1), (j+1, j+1)
        else:
            src, dst = (0, j-1), (j-1, j)
        assert tuple(sorted(apply(x, word) for x in src)) == dst
        assert shortest(src, dst) == (m + 2, 1)
        assert {apply(x, word) for x in B} == {1}
        assert apply(j, word) == m + j % ell
        words[j] = word
    # Obtain the independent shortest pair word, without guessing its first letter.
    target = index[1,r-1]
    source = index[r-2,r-1]
    previous = {source: (None, None)}
    todo = deque([source])
    while target not in previous:
        cur = todo.popleft()
        for a,y in enumerate(transitions[cur]):
            if y not in previous:
                previous[y] = (cur, a)
                todo.append(y)
    cur = target
    suffix = []
    while cur != source:
        cur, letter = previous[cur]
        suffix.append(letter)
    V = tuple(reversed(suffix))
    assert len(V) == m+min(ell,4) and V[0]==1
    assert {apply(x, V) for x in set(range(m,r)) | {1}} == B

    def route(x):
        if x == 0:
            return ((1,), V)
        if 2 <= x < m:
            return (words[x], V)
        return (V,)

    for x in set(range(r)) - B:
        path = route(x)
        for word in path:
            x = apply(x, word)
        assert x in B
        assert len(path) <= 2 and sum(map(len, path)) <= 2*m+2+min(ell,4)

    # Replay on the whole actual set, charging all letters including those inside macros.
    alive = set(rows[1])
    total = 1
    while alive - B:
        start = len(alive - B)
        for word in route(min(alive - B)):
            for a in word:
                alive = {rows[a][y] for y in alive}
            total += len(word)
        assert len(alive - B) < start
    alive = {rows[1][y] for y in alive}
    assert alive == {1} and total+1 <= 2+m*(2*m+2+min(ell,4))
    return len(words)

def check_census(ell, table, full_menu):
    m, r = 2*ell, 3*ell
    B = {1, r-1}
    for order in ((0,1),(1,0)):
        rows = table(ell)
        full = full_menu(tuple(rows[i] for i in order))
        menu_closers = [(f,w) for f,w in full if {f[x+1]-1 for x in (r-2,r-1)} == B]
        optimal = min(len(w) for f,w in menu_closers)
        assert optimal == m+min(ell,4)
        for f,w in menu_closers:
            if len(w)==optimal:
                assert order[w[0]]==1 and all(f[x+1]-1 in B for x in {*range(m,r),1})
        words = [f for f,w in full if all(f[x+1]-1 in B for x in B)]
        immediate = {x for x in range(r) if any(f[x+1]-1 in B for f in words)}
        second = {x for x in range(r) if any(f[x+1]-1 in immediate for f in words)}
        missing = set(rows[1]) - immediate
        assert second == set(range(r))
        expected_missing = ({4} if order==(0,1) else set()) if ell==3 else {2}
        assert missing == expected_missing
        print('ell/order/menu/preservers/missing from Qb in one action:',
              ell, order, len(full), len(words), sorted(missing))

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--project', type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument('--full', action='store_true', help='also compute full menus at 12 and 15 states')
    opts = ap.parse_args()
    sys.path.insert(0, str(opts.project))
    from binary_slow_gate_check import table, full_menu
    total = 0
    for ell in range(3, 14):
        for h in range(2, 7):
            total += verify_parameter(ell, h, table)
    print('unique labelled shortest pair words across 55 parameter pairs:', total)
    for ell in ((3,4,5) if opts.full else (3,)):
        check_census(ell, table, full_menu)
