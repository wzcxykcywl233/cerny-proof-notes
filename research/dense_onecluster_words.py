"""Finite certificate for the long-parameter recurrence in dense_onecluster_words.md."""
from itertools import product


def raw_step(k, state, letter):
    if letter < 2:
        return 3 + int(state % k == letter)
    if state in (0, 5):
        return 5
    if state == 7:
        return 1
    if 9 <= state <= k-3 and state % 3 == 0:
        return 4
    return 3


def row_data(k, word):
    n = 2*k
    # Direct function composition on the original rows, plus unwrapped distances.
    ends, increments = [], []
    for source in range(n):
        x = source
        for a in word:
            x += raw_step(k, x % n, a)
        ends.append(x % n)
        increments.append(x-source)
    seen = set()
    periodic = []
    for x in range(n):
        path = {}
        while x not in seen:
            path[x] = len(path)
            seen.add(x)
            x = ends[x]
        if x in path:
            cycle = list(path)[path[x]:]
            distance = sum(increments[z] for z in cycle)
            assert distance % n == 0
            periodic.append((len(cycle),distance//n))
    return sorted(periodic)


def passage(k, word, start):
    """One wrap in the periodically driven original-letter walk."""
    x, phase = start
    ticks = 0
    while x < 2*k:
        x += raw_step(k,x,word[phase])
        phase = (phase+1) % len(word)
        ticks += 1
    return (x-2*k,phase), ticks


def all_words(d):
    return product(range(3), repeat=d)


def main():
    four = (0,1,1,2)
    for k in range(11,60,3):
        counts = [sum(len(row_data(k, word)) == 1 for word in all_words(d))
                  for d in range(1,4)]
        unique = row_data(k,four)
        assert len(unique) == 1
        p, winding = unique[0]
        assert p == ((k-1)//2 if k%2 else (10 if k==20 else (2*k-1)//3))
        if k % 2:
            assert counts[:2] == [0,0]
            if k % 18 == 5:
                assert counts[2] == 0
            else:
                assert len(row_data(k,(1,1,2))) == 1
        else:
            assert counts[0] == 0 and len(row_data(k,(0,1))) == 1
        print(k, counts, 'four-letter period and wraps:',p,winding)
    # Independent seam equality at the beginning of the provably periodic range.
    comparisons = 0
    for k in (47,50,53,56,59):
        for d in range(1,5):
            for word in all_words(d):
                for x in range(5):
                    for phase in range(d):
                        end, length = passage(k,word,(x,phase))
                        after, longer = passage(k+3*d,word,(x,phase))
                        assert end == after and longer == length+2*d
                        comparisons += 1
    print("Verified independent first-return comparisons:", comparisons)


if __name__ == '__main__':
    main()
