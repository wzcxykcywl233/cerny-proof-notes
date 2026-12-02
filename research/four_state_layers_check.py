"""Four-state census with ordered letters, state relabeling, and F2 prefix lists."""
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations, product

INF = 1000


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


@lru_cache(None)
def actions(f):
    return tuple(sum(1 << y for y in {f[i] for i in bits(s)}) for s in range(1 << len(f)))


def dist(edges, seeds):
    found = {s: '' for s in seeds}
    queue = deque(found)
    while queue:
        s = queue.popleft()
        for i, t in enumerate(edges[s]):
            if t not in found:
                found[t] = found[s] + 'ab'[i]
                queue.append(t)
    return found


def menu(rows):
    n = len(rows[0])
    terms = [s for s in range(1 << n) if len(bits(s)) <= 2]
    d = len(terms)
    pivots = {}
    def add(f):
        value = sum(1 << (i*d + terms.index(actions(f)[s])) for i, s in enumerate(terms))
        while value:
            j = value.bit_length()-1
            if j not in pivots:
                pivots[j] = value
                return True
            value ^= pivots[j]
        return False
    identity = tuple(range(n))
    assert add(identity)
    keep = [('', identity)]
    for w, f in keep:
        if len(w) == d-1:
            break
        for letter, a in zip('ab', rows):
            g = tuple(a[y] for y in f)
            if add(g):
                keep.append((w+letter,g))
    return keep


def domain(B, alph, rows):
    n = len(rows[0])
    def back(S):
        old = -1
        while old != S:
            old = S
            for a in alph:
                S |= sum(1 << x for x, y in enumerate(rows[a]) if S >> y & 1)
        return S
    full = (1 << n)-1
    return full ^ back(full ^ back(B))


def better(old, new):
    return old is None or (len(new), new) < (len(old), old)


def best_layers(rows, edges, seeds):
    # finish[B][s] is a shortest certified suffix for s using outer layer B.
    # A distinct terminal fibre may realize each such minimum.
    n = len(rows[0])
    full = (1 << n)-1
    finish = {B:{} for B in range(1,full+1)}
    for B,w in seeds.items():
        finish[B] = {s:w for s in range(1,full+1) if s & ~B == 0}
    for B in sorted(finish, key=lambda s: len(bits(s))):
        if not finish[B]:
            continue
        for alph in [(0,), (1,), (0,1)]:
            if any(actions(rows[a])[B] & ~B for a in alph):
                continue
            K = domain(B, alph, rows)
            if B == K:
                continue
            best = dict(finish[B])
            # Relax within the one chosen subalphabet until its best cost to
            # the inner layer is known. Costs at inner states may differ.
            changed = True
            while changed:
                changed = False
                for s in range(1,full+1):
                    if s & ~K:
                        continue
                    for a in alph:
                        t = edges[s][a]
                        if t in best:
                            w = 'ab'[a] + best[t]
                            if better(best.get(s), w):
                                changed = True
                                best[s] = w
            for s,w in best.items():
                if better(finish[K].get(s), w):
                    finish[K][s] = w
    result = {}
    for vals in finish.values():
        for s,w in vals.items():
            if better(result.get(s), w):
                result[s] = w
    return result


def compose(s, w, edges):
    for a in w:
        s = edges[s]['ab'.index(a)]
    return s


def choose(cuts, tail):
    return min(((len(v)+len(tail[s]),v,tail[s],s) for s,v in cuts.items() if s in tail),
               default=(INF,'','',0))


def measure(rows, rank=2):
    n = len(rows[0])
    full = (1 << n)-1
    states = {i:[r[i] for r in rows] for i in range(n)}
    if any(len(dist(states,[x])) != n for x in states):
        return None
    edges = list(zip(*(actions(f) for f in rows)))
    pref = dist(edges,[full])
    if not any(len(bits(s)) == 1 for s in pref):
        return None
    unrestricted = {s:w for s,w in pref.items() if len(bits(s)) == rank}
    exact = {}
    for s in unrestricted:
        paths = dist(edges,[s])
        exact[s] = min((w for t,w in paths.items() if len(bits(t)) == 1), key=lambda w:(len(w),w))
    cuts, fibres = {}, {}
    for w,f in menu(rows):
        s = actions(f)[full]
        if len(bits(s)) == rank:
            cuts.setdefault(s,w)
        for y in set(f):
            b = sum(1 << i for i in range(n) if f[i] == y)
            if 1 < len(bits(b)) < n:
                fibres.setdefault(b,w)
    unrestricted_min = choose(unrestricted,exact)
    menu_min = choose(cuts,exact)
    results = []
    for max_size in (2,n-1):
        use = {b:w for b,w in fibres.items() if len(bits(b)) <= max_size}
        layer = best_layers(rows,edges,use)
        layer_min = choose(cuts,layer)
        # Up to h arbitrary original letters after the cut, then layered suffix.
        dbridge = None
        if menu_min[0] < INF:
            cost = layer
            for h in range((1 << n) + 1):
                if choose(cuts,cost)[0] == menu_min[0]:
                    dbridge = h
                    break
                updated = dict(cost)
                for s in range(1,full+1):
                    for a,t in enumerate(edges[s]):
                        if t in cost:
                            v = 'ab'[a]+cost[t]
                            if better(updated.get(s),v):
                                updated[s] = v
                cost = updated
        if max_size == n-1 and menu_min[0] < INF:
            assert dbridge is not None
        for total,v,w,s in (unrestricted_min,menu_min,layer_min):
            if total < INF:
                assert compose(full,v,edges)==s and len(bits(compose(s,w,edges)))==1
        results.append((layer_min,dbridge))
    return unrestricted_min,menu_min,results,fibres,cuts,edges


def orbit(rows):
    all_forms = set()
    n = len(rows[0])
    for p in permutations(range(n)):
        inv = [p.index(i) for i in range(n)]
        all_forms.add(tuple(tuple(p[f[i]] for i in inv) for f in rows))
    return all_forms


def category(a,b,c):
    if a == INF:
        return 'no_target_rank'
    if b == INF:
        return 'no_menu_cut'
    if c == INF:
        return 'no_layer' if a==b else 'menu_loss_no_layer'
    return ('equal' if a==b==c else
            'layer_loss' if a==b else
            'menu_loss' if b==c else 'both_losses')


def census(rank=2):
    n=4
    maps = [f for f in product(range(n), repeat=n) if len(set(f)) >= 2]
    seen = set()
    counts = [Counter(),Counter()]
    classes = [Counter(),Counter()]
    bridges = [Counter(),Counter()]
    gap = [Counter(),Counter()]
    exceptional = []
    statuses = {}
    flags = Counter()
    total = ordered_classes = 0
    for rows in product(maps, repeat=2):
        if rows in seen:
            continue
        forms = orbit(rows)
        seen.update(forms)
        assert min(forms)==rows
        data = measure(rows, rank)
        if data is None:
            continue
        total += len(forms)
        ordered_classes += 1
        free,men,opt,fibres,cuts,edges = data
        for j,(layer,bridge) in enumerate(opt):
            key = category(free[0],men[0],layer[0])
            counts[j][key] += len(forms)
            classes[j][key] += 1
            bridges[j][bridge] += len(forms)
            if layer[0] < INF:
                gap[j][layer[0]-men[0]] += len(forms)
            if (j,key) == (0,"no_layer") and any(len(bits(b)) == 2 for b in fibres):
                flags["two_point_seeds_but_no_layer"] += len(forms)
            if j == 1:
                statuses[rows] = key
                if key in ('layer_loss','no_layer'):
                    # Seek a first true drop in a single raw step followed by
                    # a *proper-fibre* word from the exact same menu.
                    repairs = []
                    for s,v in cuts.items():
                        for i,a in enumerate('ab'):
                            t = edges[s][i]
                            if len(bits(t)) != 2:
                                continue
                            for w,f in menu(rows):
                                if len(bits(actions(f)[t])) == 1 and len(set(f)) > 1:
                                    repairs.append((len(v)+1+len(w), v, a, w, s, t))
                    repair = min(repairs)
                    assert repair[0] == free[0]
                    exceptional.append((rows, key, repair))
    print('eligible ordered labeled tables and state-relabeling classes',total,ordered_classes)
    for j in range(2):
        print('max fibre',j+2,'counts',dict(counts[j]),'classes',dict(classes[j]),
              'optimal approach length',dict(bridges[j]),'finite suffix overcharge',dict(gap[j]))
    unordered = Counter()
    for rows, status in statuses.items():
        other = min(orbit(rows[::-1]))
        if rows <= other:
            unordered[tuple(sorted((status,statuses[other])))] += 1
    print("unordered classes (original/reversed alph)", dict(unordered), "coverage flags", dict(flags))
    for row in exceptional:
        print('exceptional ordered class; optimal replay',row)
    assert (total, ordered_classes)==(18456,769)
    expected_full = ({'equal':18456} if rank == 2 else
                     {'no_target_rank':1944, 'equal':16416, 'no_layer':72, 'layer_loss':24})
    expected_two = ({'equal':14952,'no_layer':1968,'layer_loss':1536} if rank == 2 else
                    {'equal':8736,'no_layer':6720,'layer_loss':1056,'no_target_rank':1944})
    assert counts == [expected_two, expected_full]
    assert len(exceptional) == (0 if rank == 2 else 4)
    return total,counts,classes,bridges,gap


def probe():
    # The three-state degeneracy from the handoff precedes the four-state filter.
    old = ((0,0,0),(0,1,1))
    assert len(orbit(old) | orbit(old[::-1])) == 12
    edge3 = list(zip(*(actions(row) for row in old)))
    assert 3 not in best_layers(old,edge3,{6:'b'})
    assert set(actions(f)[7] for _,f in menu(old)) == {7,1,3}

    rows = ((0,0,1,3),(3,1,3,2))
    free, men, result, fibres, cuts, edges = measure(rows,3)
    assert free[0] == men[0] == 7 and result[1][0][0] == INF
    assert set(fibres) == {3,5,7,10,12,13} and cuts == {11:'a',14:'b'}
    table = {tuple(range(4)):''}
    queue = deque(table)
    while queue:
        f = queue.popleft()
        for row, letter in zip(rows,'ab'):
            g = tuple(row[y] for y in f)
            if g not in table:
                table[g] = table[f]+letter
                queue.append(g)
    extra = {}
    for f,w in table.items():
        for z in set(f):
            b=sum(1<<i for i,y in enumerate(f) if y==z)
            if 1<len(bits(b))<4 and b not in fibres:
                extra.setdefault(b,w)
    assert len(table)==79 and extra == {11:'ababaa'}
    assert compose(15,'aa',edges)==9 and compose(9,'babaa',edges)==1
    assert 'babaa' in {w for w,_ in menu(rows)}
    for b in fibres:
        d = best_layers(rows,edges,{b:fibres[b]})
        assert 11 not in d and 14 not in d
    print('Three-state degenerate class and 79-element transition monoid verified.')


if __name__ == '__main__':
    probe()
    for rank in (2, 3):
        print('cut rank',rank)
        census(rank)
