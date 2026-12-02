from itertools import combinations, product
from collections import deque
from math import inf


def graph_distances(neighbors):
    result = []
    for start in range(len(neighbors)):
        d = [-1] * len(neighbors)
        d[start] = 0
        queue = deque([start])
        while queue:
            x = queue.popleft()
            for y in neighbors[x]:
                if d[y] < 0:
                    d[y] = d[x] + 1
                    queue.append(y)
        result.append(d)
    return result


def subset_map(images):
    table = [0] * (1 << len(images))
    bit_images = [1 << x for x in images]
    for mask in range(1, len(table)):
        bit = mask & -mask
        table[mask] = table[mask ^ bit] | bit_images[bit.bit_length()-1]
    return tuple(table)


def shortest(alphabet, full):
    if full == 1:
        return 0
    queue = deque([(full, 0)])
    seen = {full}
    while queue:
        mask, d = queue.popleft()
        for table in alphabet:
            new = table[mask]
            if new & (new-1) == 0:
                return d+1
            if new not in seen:
                queue.append((new, d+1))
                seen.add(new)
    return None


def strongly_connected(full, letters):
    # Reachability for every single state by forward closure.
    for i in range(full.bit_length()):
        visited = 1 << i
        while True:
            advanced = visited
            for table in letters:
                advanced |= table[visited]
            if advanced == full:
                break
            if advanced == visited:
                return False
            visited = advanced
    return True


def test_graph(name, n, edges):
    adj = [[] for _ in range(n)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    d = graph_distances(adj)
    between = [[[d[x][y] == d[x][z] + d[z][y] for z in range(n)]
                for y in range(n)] for x in range(n)]
    triples = [(x,z,y) for x,y in combinations(range(n),2)
               for z in range(n) if z not in (x,y) and between[x][y][z]]
    maps = [f for f in product(range(n), repeat=n)
            if all(between[f[x]][f[y]][f[z]] for x,z,y in triples)]
    full = (1 << n)-1
    forward = [subset_map(f) for f in maps]
    is_tree = len(edges) == n-1
    leaf_count = sum(len(ns) == 1 for ns in adj)
    cuts = {min(mask, full ^ mask) for mask in range(1,full)
            if all(((mask >> x) & 1) != ((mask >> y) & 1)
                   or ((mask >> x) & 1) == ((mask >> z) & 1)
                   for x,z,y in triples)}
    code = sorted(cuts)
    # Table for the unsigned split automaton, with the sink represented by
    # an extra bit so its full-set BFS computes a reset length directly.
    dual = []
    separation = len({tuple(mask >> x & 1 for mask in code) for x in range(n)}) == n
    for f in maps:
        images = []
        for mask in code:
            pull = sum(1 << x for x,y in enumerate(f) if mask >> y & 1)
            pull = min(pull, full ^ pull)
            images.append(0 if pull == 0 else code.index(pull)+1)
        dual.append(subset_map((0,)+tuple(images)))
    checked = sync = strong = worst = worst_strong = 0
    for i,j in combinations(range(len(maps)),2):
        checked += 1
        letters = (forward[i],forward[j])
        price = shortest(letters, full)
        if separation:
            dual_price = shortest((dual[i],dual[j]),(1 << (len(code)+1))-1)
            assert dual_price == price
        if price is None:
            continue
        sync += 1
        worst = max(price,worst)
        if separation:
            assert price <= len(code)*(len(code)+1)//2
        if is_tree and leaf_count == 2:
            assert price <= 2*n-3
        if is_tree and strongly_connected(full,letters):
            strong += 1
            assert price <= 2*n-1-leaf_count
            worst_strong = max(worst_strong,price)
    print(name, 'n',n,'maps',len(maps),'binary_alphabets',checked,'sync',sync,
          'max',worst,'cuts',len(cuts),'tree_strong',strong,'strong_max',worst_strong,flush=True)


def tight_path_examples():
    # With a weakly monotone letter, the images of initial endpoints are
    # sufficient, but here track actual subsets to check both explicit words.
    for n in range(2, 65):
        examples = [(tuple(n-1-i for i in range(n)),
                     tuple(max(0, n-2-i) for i in range(n)))]
        if n >= 4:
            examples.append(((0,1) + tuple(i-1 for i in range(2,n)),
                             (n-1,1) + (0,)*(n-2)))
        for fs in examples:
            start = frozenset(range(n))
            seen = {start}
            queue = deque([(start, 0)])
            while queue:
                current, distance = queue.popleft()
                if len(current) == 1:
                    assert distance == 2*n - 3
                    break
                for f in fs:
                    image = frozenset(f[i] for i in current)
                    if image not in seen:
                        seen.add(image)
                        queue.append((image, distance+1))
            else:
                raise AssertionError(n)
    print('two tight path families through n=64', flush=True)


def cut_orbits():
    for n in (4,6,8,10):
        full = (1 << n)-1
        cycle = tuple((x+1) % n for x in range(n))
        cerny = tuple(x if x != n-1 else 0 for x in range(n))
        swap = (1,0)+tuple(range(2,n))
        skip = (2,)+tuple(range(1,n))
        for family, expected in (((cycle,cerny), n*(n-1)//2),
                                  ((cycle,swap,skip), (1 << (n-1))-1)):
            seen = {1}
            todo = [1]
            while todo:
                mask = todo.pop()
                for f in family:
                    pre = sum(1 << i for i,y in enumerate(f) if mask >> y & 1)
                    pre = min(pre, full ^ pre)
                    if pre and pre not in seen:
                        seen.add(pre)
                        todo.append(pre)
            assert len(seen) == expected
    print('closed split orbit sizes through even n=10', flush=True)


def tight_stars():
    for n in range(2, 13):
        identity = list(range(n))
        delete = identity.copy()
        delete[1] = 0
        letters = [subset_map(delete)]
        for leaf in range(1, n - 1):
            swap = identity.copy()
            swap[leaf], swap[leaf + 1] = swap[leaf + 1], swap[leaf]
            letters.append(subset_map(swap))
        assert shortest(letters, (1 << n) - 1) == n * (n - 1) // 2
    print('tight absorbing stars through n=12', flush=True)


if __name__ == '__main__':
    tight_stars()
    tight_path_examples()
    cut_orbits()
    for n in range(2,7):
        test_graph('path',n,[(i,i+1) for i in range(n-1)])
    test_graph('star',5,[(0,i) for i in range(1,5)])
    test_graph('fork',5,[(0,1),(1,2),(1,3),(3,4)])
    test_graph('hexagon',6,[(i,(i+1)%6) for i in range(6)])
    test_graph('ladder',6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)])

