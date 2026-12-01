"""Real forward subsets, exact inverse fibers, and explicit shared schedules."""
from collections import deque
from fractions import Fraction


def ceil_div(x, y):
    return (x + y - 1) // y


def ranks(c, m):
    full = (1 << c) - 1

    def turn(mask, j):
        return ((mask << j) | (mask >> (c-j))) & full

    reached = {full}
    todo = deque([(full, 0)])
    first = {c: 0}
    while todo and 1 not in first:
        mask, length = todo.popleft()
        children = [turn(mask, j) for j in range(1, m + 1)]
        children.append(turn((mask & ~1) | ((mask & 1) << 1), 1))
        for child in children:
            if child not in reached:
                reached.add(child)
                todo.append((child, length+1))
                first.setdefault(bin(child).count("1"), length+1)
    return first


def inverse_arcs(c, m):
    rows = [tuple((x+j) % c for x in range(c)) for j in range(1, m+1)]
    rows.append(tuple((x+1+(x == 0)) % c for x in range(c)))
    distance = {1 << x: 0 for x in range(c)}
    todo = deque(distance)
    while todo:
        mask = todo.popleft()
        for row in rows:
            pred = sum(1 << x for x, y in enumerate(row) if mask & (1 << y))
            if pred not in distance:
                distance[pred] = distance[mask] + 1
                todo.append(pred)
    return distance


def min_cover(cur, c):
    # Least average growth of the lifted canonical-arc end map.
    clock = position = 0
    seen = {}
    while position % c not in seen:
        seen[position % c] = (position, clock)
        position += cur[position % c]
        clock += 1
    start, tick = seen[position % c]
    return Fraction(position-start, c*(clock-tick))


def arc_checks(c, m):
    distances = inverse_arcs(c, m)
    step = 1 + ceil_div(c-2, m)
    reset = 1 + (c-2) * step
    assert distances[(1 << c)-1] == reset
    times = [[0] for x in range(c)]
    for x in range(c):
        arc = 1 << x
        for j in range(2, c+1):
            arc |= 1 << ((x+j-1) % c)
            got = min(h for mask,h in distances.items() if not (arc & ~mask))
            predicted = min(reset, ceil_div((-x) % c, m) + 1 + (j-2)*step)
            assert got == predicted, (c,m,x,j,predicted,got)
            times[x].append(got)
    checked = 0
    for b in range(1, c):
        if c % b:
            continue
        q = c // b
        threshold = 1 + (q-2)*step + ceil_div(c-q, m)
        for h in (threshold-1, threshold):
            lengths = [sum(x <= h for x in t) for t in times]
            assert (b * min_cover(lengths, c) >= 1) == (h == threshold)
            checked += 1
    return checked


def schedule(c, b, m):
    k = c-b
    if c % b == 0 and c//b >= 3 and (c//b-1) % m == 0:
        q = c//b
        return [j*q + i*(c-1) for i in range(q-1) for j in range(b)]
    if m == 2 and 3*b >= c:
        if k <= b:
            return [2*j for j in range(k)]
        # lengths of the gaps immediately BEFORE each current root
        widths = [3]*(k-b) + [2]*(2*b-k)
        starts = [0]
        for width in widths[1:]:
            starts.append(starts[-1]+width)
        return starts + [x+c-1 for x in starts[:k-b]]
    return None


def word_from_schedule(events, m):
    word = [0]  # 0 denotes the singular row
    for left,right in reversed(list(zip(events, events[1:]))):
        count, rem = divmod(right-left-1, m)
        word.extend([m] * count)
        if rem:
            word.append(rem)
        word.append(0)
    return word


def run(c, word):
    states = set(range(c))
    for letter in word:
        if letter:
            states = {(x+letter) % c for x in states}
        else:
            states = {(x+1+(x == 0)) % c for x in states}
    return states


if __name__ == "__main__":
    arcs = schedules = 0
    for c in range(3, 17):
        for m in range(2, min(5, c-1)+1):
            arcs += arc_checks(c, m)
            shortest = ranks(c, m)
            for b in range(1, c):
                events = schedule(c, b, m)
                if events is None:
                    continue
                word = word_from_schedule(events, m)
                assert len(word) == shortest[b], (c, b, m, len(word), shortest[b])
                assert len(run(c, word)) == b
                schedules += 1
    print("paired single-cover threshold tests", arcs, "exact multi-root replays", schedules)
    for b in (3, 9, 27):
        c, m = 81, 2
        q = c // b
        independent = c*(q-1)//2
        word = word_from_schedule(schedule(c, b, m), m)
        assert len(word) == independent + (b-1)*(q-1)//2
        assert len(run(c, word)) == b
        print("c=81, b, ideal, independent, shared", b, q-1, independent, len(word))
