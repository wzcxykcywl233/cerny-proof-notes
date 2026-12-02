"""Construct the strict single-missing route. States and letters are numbered from 0.

Use construct_route(rows, f), or pass {"rows": [...], "f": 0} on stdin:
    python3 construct_route.py < automaton.json
The output gives an original-letter word, its prefix, and its successive merges.
Only the bounded return test may enumerate subsets. The routing steps use points.
"""
import json
import sys
from heapq import heappop, heappush


def require(condition, message):
    if not condition:
        raise ValueError(message)


def image(points, row):
    return frozenset(row[q] for q in points)


def replay(points, word, rows):
    for letter in word:
        points = image(points, rows[letter])
    return frozenset(points)


def reachable(start, edges):
    seen, pending = {start}, [start]
    while pending:
        for target in edges[pending.pop()]:
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return seen


def layers(start, rows, depth):
    """Each distinct raw subset image with a shortest middle word, layer by layer."""
    frontier, seen = {start: ()}, {start}
    for level in range(depth + 1):
        if not frontier:
            break
        yield level, frontier
        if level == depth:
            break
        following = {}
        for subset, word in frontier.items():
            for letter, row in enumerate(rows):
                dest = image(subset, row)
                if dest not in seen:
                    seen.add(dest)
                    following[dest] = word + (letter,)
        frontier = following


def shortest_point_route(starts, targets, actions):
    """Multi-source Dijkstra; edges carry their cost in original letters."""
    previous = {q: None for q in starts}
    distances = {q: 0 for q in starts}
    queue = [(0, q) for q in sorted(starts)]
    while queue:
        cost, q = heappop(queue)
        if cost != distances[q]:
            continue
        if q in targets:
            pieces = []
            while previous[q] is not None:
                q, word = previous[q]
                pieces.append(word)
            return q, tuple(letter for word in reversed(pieces) for letter in word)
        for row, word in actions:
            dest, price = row[q], cost + len(word)
            if dest not in distances or price < distances[dest]:
                distances[dest] = price
                previous[dest] = (q, word)
                heappush(queue, (price, dest))
    raise ValueError("required single-point route is unreachable")


def construct_route(rows, f):
    """Return a replayable certificate or raise ValueError outside the strict case."""
    require(isinstance(rows, (list, tuple)) and rows, "rows must be a nonempty array")
    require(all(isinstance(row, (list, tuple)) for row in rows), "each row must be an array")
    n = len(rows[0])
    require(n > 0 and all(len(row) == n for row in rows), "inconsistent or empty state set")
    require(all(type(v) is int and 0 <= v < n for row in rows for v in row),
            "transition target outside the state set")
    require(type(f) is int and 0 <= f < len(rows), "invalid letter index f")
    points = range(n)
    forward = list(zip(*rows))
    backward = [[] for _ in points]
    for q in points:
        for target in forward[q]:
            backward[target].append(q)
    require(len(reachable(0, forward)) == n and len(reachable(0, backward)) == n,
            "the raw table is not strongly connected")

    projection = rows[f]
    core = frozenset(projection)
    r, e = len(core), n - len(core)
    # The strict theorem forces e=2d-1. This bounds the recognition search
    # even on a table which has no singular return at all.
    d = (e + 1) // 2
    require(r >= 3 and d >= 3 and e == 2*d-1,
            "outside the strict case: need r>=3 and n-r=2d-1 with d>=3")
    missing, h = None, None
    for depth, frontier in layers(core, rows, d):
        for subset, middle in frontier.items():
            omitted = core - image(subset, projection)
            if not omitted:
                continue
            require(depth == d, "first singular return is earlier than the required depth")
            require(len(omitted) == 1, "a bounded return drops more than one state")
            require(missing is None or missing in omitted, "bounded singular returns miss different states")
            if missing is None:
                missing = next(iter(omitted))
                h = middle + (f,)
    require(h is not None, "no singular return at the required depth")
    x, domain = missing, core - {missing}
    # On D every bounded return must be a permutation. Conversely this
    # invariant plus h proves that the generated semigroup has minimum rank r-1.
    for _, frontier in layers(domain, rows, d):
        for subset in frontier:
            require(image(subset, projection) == domain, "a bounded return fails to permute D")
    xh = replay({x}, h, rows)
    y = next(q for q in sorted(domain) if replay({q}, h, rows) == xh)

    raw = [(row, (i,)) for i, row in enumerate(rows)]
    cheap = [(projection, (f,))]
    cheap.extend((tuple(projection[v] for v in row), (i, f)) for i, row in enumerate(rows))
    require(all(row[x] == x and image(domain, row) == domain for row, _ in cheap),
            "the two-step returns do not fix x and permute D")
    cheap_edges = [[row[q] for row, _ in cheap] for q in points]
    require(reachable(min(domain), cheap_edges) == domain, "the two-step returns are not transitive on D")
    entry_states = {q for q in points if projection[q] == x}
    a, path = shortest_point_route(domain, entry_states, raw)
    t = path + (f,)
    assert len(t) == d + 2 and replay({a}, t, rows) == {x}

    prefix = (f,) + h
    current = replay(points, prefix, rows)
    assert current == domain
    word, segments = list(prefix), []
    p = r - 1
    while len(current) > 1:
        k = len(current)
        _, first = shortest_point_route(current, {a}, cheap)
        switched = replay(current, first + t, rows)
        assert len(first) <= 2*(p-k) and x in switched and switched <= core
        second = ()
        if len(switched) == k:
            _, second = shortest_point_route(switched - {x}, {y}, cheap)
            assert len(second) <= 2*(p-k+1)
            assert {x, y} <= replay(switched, second, rows)
        step = first + t + second + h
        after = replay(current, step, rows)
        limit = len(t) + len(h) + 4*(p-k) + 2
        assert after <= domain and len(after) < k and len(step) <= limit
        segments.append(dict(before=sorted(current), after=sorted(after),
                             word=list(step), length=len(step), bound=limit))
        word.extend(step)
        current = after
    bound = d + 2 + (r-2)*(n+r)
    assert replay(points, word, rows) == current and len(word) <= bound
    return dict(n=n, r=r, d=d, f=f, x=x, D=sorted(domain), y=y, a=a,
                h=list(h), t=list(t), prefix=list(prefix), segments=segments,
                word=word, length=len(word), bound=bound, final=next(iter(current)))


if __name__ == "__main__":
    try:
        spec = json.load(sys.stdin)
        certificate = construct_route(spec["rows"], spec["f"])
    except (ValueError, KeyError, TypeError) as error:
        sys.exit("cannot construct route: " + str(error))
    print(json.dumps(certificate))
