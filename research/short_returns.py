"""Check short returns on full transition tables and constrained words on C_n."""

from collections import deque
from heapq import heappop, heappush
from itertools import product
from random import Random


def compose(first, second):
    return tuple(second[y] for y in first)


def transformations(n, letters, depth):
    seen = {tuple(range(n))}
    front = seen.copy()
    for _ in range(depth):
        front = {compose(f, a) for f in front for a in letters} - seen
        seen.update(front)
        if not front:
            break
    return seen


def image(points, transformation):
    return frozenset(transformation[x] for x in points)


def least_rank(points, letters):
    initial = frozenset(points)
    best = len(initial)
    todo = deque([initial])
    seen = {initial}
    while todo and best > 1:
        current = todo.popleft()
        for letter in letters:
            nxt = image(current, letter)
            if nxt not in seen:
                seen.add(nxt)
                best = min(best, len(nxt))
                todo.append(nxt)
    return best


def check(letters, prefixes):
    n = len(letters[0])
    expected = least_rank(range(n), letters)
    nonstable = 0
    levels = {}
    for b in prefixes:
        R = set(b)
        depth = n - len(R) + 1
        if depth not in levels:
            levels[depth] = transformations(n, letters, depth)
        macros = {compose(f, b) for f in levels[depth]}
        assert least_rank(R, macros) == expected, (letters, b)
        nonstable += len(set(compose(b, b))) < len(R)
    return len(prefixes), nonstable, expected > 1


def shortest_reset(points, letters):
    todo = deque([(frozenset(points), 0)])
    seen = {todo[0][0]}
    while todo:
        current, distance = todo.popleft()
        if len(current) == 1:
            return distance
        for f in letters:
            nxt = image(current, f)
            if nxt not in seen:
                seen.add(nxt)
                todo.append((nxt, distance + 1))
    return None


def check_fold(letters, length):
    s = len(letters[0])
    # p=0, p'=s. All calculations use the genuine lifted transition tables.
    gate = tuple(range(s)) + (0,)
    swap = (s,) + tuple(range(1, s)) + (0,)
    lifted = tuple(f + (f[0],) for f in letters) + (gate, swap)
    macros = {compose(u, gate) for u in transformations(s + 1, lifted, 2)}
    assert shortest_reset(range(s + 1), lifted) == length
    assert shortest_reset(range(s), macros) == (length + 1) // 2


def sharp_gap(n):
    rotation = tuple((i + 1) % n for i in range(n))
    gate = tuple(i % 2 for i in range(n))
    trans = tuple(range(n))
    for j in range(n):
        size = len(image((0, 1), compose(trans, gate)))
        assert size == (2 if j < n - 1 else 1)
        trans = compose(trans, rotation)


def constrained_cost(n, a_price, b_price):
    # Dijkstra on the original states, keeping the number of consecutive a's.
    rotation = tuple((i + 1) % n for i in range(n))
    gate = tuple(range(n - 1)) + (0,)
    # In reverse, any singleton target is eligible. A shortest reset ends in b.
    def preimage(mask, letter):
        return sum(1 << i for i, y in enumerate(letter) if (mask >> y) & 1)

    start_masks = [preimage(1 << i, gate) for i in range(n - 1)]
    distances = {(mask, 0): b_price for mask in start_masks}
    heap = []
    for mask, run in distances:
        heappush(heap, (b_price, mask, run))
    while heap:
        d, mask, run = heappop(heap)
        if distances[(mask, run)] != d:
            continue
        if mask == (1 << n) - 1:
            return d
        moves = [(gate, b_price, 0)]
        if run < 2:
            moves.append((rotation, a_price, run + 1))
        for letter, cost, next_run in moves:
            nxt = preimage(mask, letter)
            key = (nxt, next_run)
            if nxt and d + cost < distances.get(key, float("inf")):
                distances[key] = d + cost
                heappush(heap, (d + cost, nxt, next_run))
    raise ValueError("No admissible reset")


def predicted(n, a_price, b_price):
    s = n - 1
    travel = (s - 1) * a_price + (s // 2) * b_price
    detour = ((s - 1) // 2) * b_price if s % 2 else 0
    return b_price + (s - 1) * (2 * a_price + b_price) + (s - 2) * travel + detour


def main():
    for n in (2, 3):
        maps = list(product(range(n), repeat=n))
        count = anchors = nonstable = nonsync = 0
        for letters in product(maps, repeat=2):
            prefixes = transformations(n, letters, n ** n)
            a, b, c = check(letters, prefixes)
            if not c:
                check_fold(letters, shortest_reset(range(n), letters))
            count += 1
            anchors += a
            nonstable += b
            nonsync += c
        print(f"n={n}: {count} binary tables, {anchors} table/prefix maps, "
              f"{nonstable} with rank(bb)<rank(b), {nonsync} nonsynchronizing tables")

    print("Rank-one-defect lift: exact reset length and return counts checked on all synchronizing tables above")
    rng = Random(20261129)
    for n in range(4, 9):
        anchors = nonstable = 0
        for _ in range(80):
            letters = tuple(tuple(rng.randrange(n) for _ in range(n)) for _ in range(2))
            prefixes = transformations(n, letters, 3)
            a, b, _ = check(letters, prefixes)
            anchors += a
            nonstable += b
        print(f"n={n}: 80 sampled binary tables, {anchors} prefix maps, {nonstable} nonstable")
    for n in range(3, 128, 2):
        sharp_gap(n)
    print("Alternating two-fibre example: sharp gap verified for all odd n=3..127")
    prices = [(1, 1), (7, 1), (1, 11), (2, 3)]
    for n, (a, b) in product(range(3, 33), prices):
        assert constrained_cost(n, a, b) == predicted(n, a, b), (n, a, b)
    print("C_n with no aaa: reverse Dijkstra matches formula for n=3..32, four price pairs")
    for n in (4, 5, 10, 16, 32):
        print(f"C_{n}: unit constrained {predicted(n, 1, 1)}, unrestricted {(n-1)**2}")


if __name__ == "__main__":
    main()
