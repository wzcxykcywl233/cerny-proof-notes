"""Check all rank cuts directly in the original Cerny power automaton."""
from collections import deque
import sys


def bound(n, r, slack):
    k = n - r
    longest = (n + r - 1) // r
    count = n - (longest - 1) * r
    unrestricted = k + (longest - 2) * (n - 1) + (count - 1) * longest
    return max(unrestricted, k + (k - slack - 1) * (n - 1))


def distances(edges, starts):
    result = [-1] * len(edges)
    todo = deque(starts)
    for x in todo:
        result[x] = 0
    while todo:
        x = todo.popleft()
        for y in edges[x]:
            if result[y] == -1:
                result[y] = result[x] + 1
                todo.append(y)
    return result


def check(n):
    full = (1 << n) - 1
    forward = [[] for _ in range(full + 1)]
    backward = [[] for _ in range(full + 1)]
    for mask in range(1, full + 1):
        top = mask >> (n - 1)
        a = ((mask << 1) & full) | top
        b = (mask & (full >> 1)) | top
        for nxt in (a, b):
            forward[mask].append(nxt)
            backward[nxt].append(mask)
    pre = distances(forward, [full])
    post = distances(backward, [1 << i for i in range(n)])
    optimum = (n - 1) ** 2
    assert post[full] == optimum
    values = [[float("inf")] * (n + 1) for _ in range(n)]
    for mask in range(1, full):
        if pre[mask] < 0:
            continue
        extra = pre[mask] + post[mask] - optimum
        if extra <= n:
            k = bin(mask).count("1")
            values[k][extra] = min(values[k][extra], pre[mask])
    for r in range(1, n):
        current = float("inf")
        for s in range(n + 1):
            current = min(current, values[r][s])
            assert current == bound(n, r, s), (n, r, s, current, bound(n, r, s))
    return (n - 1) * (n + 1)


if __name__ == "__main__":
    stop = int(sys.argv[1]) if len(sys.argv) > 1 else 15
    print(sum(check(n) for n in range(2, stop + 1)), "rank/budget combinations through n =", stop)
    for s in (0, 1, 5, 10, 15, 16):
        print("C25 rank five", s, bound(25, 5, s))
