"""Check the two-chain automata using physical words and subset BFS."""
from collections import deque
from itertools import product


def automaton(d, p):
    if d < 1 or p < 2:
        raise ValueError("need d >= 1 and p >= 2")
    n = p + 2 * d
    x = p
    first_chain = list(range(p + 1, p + d))
    second_chain = list(range(p + d, n))
    f = list(range(n))
    for q in first_chain:
        f[q] = x
    for q in second_chain:
        f[q] = 0
    g = list(range(n))
    cycle = [x, *first_chain, 0, *second_chain]
    for q, dest in zip(cycle, cycle[1:] + cycle[:1]):
        g[q] = dest
    a = [q if q == x else (q + 1) % p for q in f]
    return tuple(f), tuple(g), tuple(a)


def image(points, word):
    result = tuple(points)
    for letter in word:
        result = tuple(letter[q] for q in result)
    return result


def reset_threshold(rows):
    n = len(rows[0])
    full = (1 << n) - 1
    queue = deque([(full, 0)])
    visited = {full}
    while queue:
        states, depth = queue.popleft()
        for letter in rows:
            target = 0
            rest = states
            while rest:
                lowest = rest & -rest
                target |= 1 << letter[lowest.bit_length() - 1]
                rest ^= lowest
            if target & (target - 1) == 0:
                return depth + 1
            if target not in visited:
                visited.add(target)
                queue.append((target, depth + 1))
    raise AssertionError("machine did not synchronize")


def verify(d, p):
    rows = f, g, a = automaton(d, p)
    n, x = len(f), p
    domain, core = tuple(range(p + 1)), tuple(range(p))
    assert [len(set(row)) for row in rows] == [p + 1, n, p + 1]
    # Check every middle word through the claimed first singular return.
    for length in range(d + 1):
        for middle in product(rows, repeat=length):
            action = image(domain, middle + (f,))
            assert set(action[:p]) == set(core)
            assert (len(set(action)) < p + 1) == (middle == (g,) * d)
    # Verify the entire period, including nonminimal representatives of each action.
    for k in range(2 * d + 1):
        action = image(domain, (g,) * k + (f,))
        if k < d:
            expected = domain
        elif k == d:
            expected = core + (0,)
        else:
            expected = (x,) + core[1:] + (0,)
        assert action == expected
    fold = (g,) * d + (f,)
    switch_and_rotate = (g,) * (d + 1) + (a,)
    reset = (f,) + fold + (switch_and_rotate + fold) * (p - 1)
    expected = (2 * p - 1) * d + 3 * p - 1
    assert len(reset) == expected and set(image(range(n), reset)) == {0}
    observed = reset_threshold(rows)
    assert observed == expected
    return n, observed


if __name__ == "__main__":
    print("d p n reset_threshold")
    for d, p in ((1, 2), (2, 3), (3, 2), (3, 3), (3, 5),
                 (3, 7), (4, 3), (4, 5), (5, 11)):
        n, threshold = verify(d, p)
        print(d, p, n, threshold)
