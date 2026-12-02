"""核验同段的纤维外积界和空位交数界。仅使用 Python 标准库。"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, product
from math import comb
from random import Random


@lru_cache(maxsize=None)
def colour_pairs(fibres, colours):
    """每个纤维可恰用 min(f, t) 色，额外使用新色只会增加已见色对。"""
    pairs = list(combinations(range(colours), 2))
    reachable = {0}
    for size in fibres:
        if size >= colours:
            return len(pairs)
        choices = []
        for chosen in combinations(range(colours), size):
            choices.append(sum(1 << i for i, (x, y) in enumerate(pairs)
                               if x in chosen and y in chosen))
        reachable = {seen | choice for seen in reachable for choice in choices}
    return max(bin(seen).count("1") for seen in reachable)


def image_of(subset, letter):
    return frozenset(letter[x] for x in subset)


def optimal_last_letters(start, letters, prices):
    """比较所有最低价路径，至每个等秩中间像保留并列路径中最长者。"""
    queue = [(0, 0, tuple(sorted(start)))]
    best = {start: (0, 0)}
    optimum = None
    terminals = []
    while queue:
        cost, minus_length, points = heappop(queue)
        if optimum is not None and cost >= optimum:
            break
        if best[frozenset(points)] != (cost, minus_length):
            continue
        for a, price in zip(letters, prices):
            target = image_of(points, a)
            label = (cost + price, minus_length - 1)
            if len(target) == len(start):
                if target not in best or label < best[target]:
                    best[target] = label
                    heappush(queue, (*label, tuple(sorted(target))))
            elif optimum is None or label[0] <= optimum:
                if optimum is None or label[0] < optimum:
                    terminals = []
                    optimum = label[0]
                counts = Counter(a[x] for x in points)
                fibres = tuple(sorted(f for f in counts.values() if f > 1))
                terminals.append((-label[1], fibres))
    return set(terminals)


def check(n, start, letters, prices):
    h = n - len(start)
    matches = 0
    for length, fibres in optimal_last_letters(start, letters, prices):
        for colours in range(2, 6):
            m = colour_pairs(fibres, colours)
            assert length * m <= comb(h + colours, 2)
        d = sum(f - 1 for f in fibres)
        g = sum(Fraction((f - 1)**2, f) for f in fibres)
        if d > h:
            assert length == 1
        elif h - d < g:
            assert (length - 1) * (g + d - h) <= 2*d - h
        matches += 1
    return matches


def family(u):
    n = 3 * u
    letters = [
        tuple(3 * (i // 3) + (i + 1) % 3 for i in range(n)),
        tuple(i - 2 if i % 3 == 2 else i for i in range(n)),
        tuple((i + 3) % n for i in range(n)),
        tuple(0 if i == n - 1 else i for i in range(n)),
    ]
    start = image_of(range(n), letters[1])
    assert optimal_last_letters(start, letters, (1,)*4) >= {(3, (2,)*u)}
    assert all(length == 3 for length, _ in optimal_last_letters(start, letters, (1,)*4))


def main():
    count = 0
    initials = 0
    automata = 0
    random = Random(834023)
    for n in range(3, 9):
        if n == 3:
            mappings = list(product(range(n), repeat=n))
            tables = product(mappings, repeat=2)
        else:
            tables = ([tuple(random.randrange(n) for _ in range(n)) for _ in range(3)]
                      for _ in range(35))
        for letters in tables:
            automata += 1
            prices = tuple(1 + a for a in range(len(letters)))
            for k in range(2, n + 1):
                for points in combinations(range(n), k):
                    initials += 1
                    count += check(n, frozenset(points), letters, prices)
    for u in range(1, 23):
        family(u)
    print(f'{automata} tables, {initials} subsets, {count} distinct optimum segment profiles')
    print('Three-step family checked for 1 through 22 copies')


if __name__ == '__main__':
    main()
