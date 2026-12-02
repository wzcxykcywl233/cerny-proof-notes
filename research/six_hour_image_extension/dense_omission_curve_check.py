"""Original-row BFS and replay of the complete omission budget formula.
Use --max-h 15 for a longer exact audit. All origins of each BFS are reachable.
"""
import argparse
from collections import deque


def count(mask):
    return mask.bit_count() if hasattr(int, "bit_count") else bin(mask).count("1")


def row_action(row):
    chunks = []
    for i in range(0, len(row), 8):
        chunk = [0]
        for y in row[i:i+8]:
            chunk += [s | (1 << y) for s in chunk]
        chunks.append(chunk)

    def move(mask):
        answer = 0
        for chunk in chunks:
            answer |= chunk[mask & 255]
            mask >>= 8
        return answer
    return move


def raw(h):
    p = 2*h+1
    a = [i//p*p+(i+1)%p for i in range(2*p)]
    f = [i+p if i<h else i for i in range(p)] + [h if i<h else i for i in range(p)]
    return row_action(a), row_action(f)


def solve(h, b, moves):
    a, f = moves
    p = 2*h+1
    full = (1 << (2*p))-1
    F = f(full)
    frames = [F]
    for _ in range(p-1):
        frames.append(a(frames[-1]))
    y = (h-1)//2
    S = F ^ (1 << (p+y))
    minimum = p-1-b
    roots = [full] + frames
    parent = {root: None for root in roots}
    queue = deque(roots)
    while queue:
        current = queue.popleft()
        if current & ~S == 0:
            end = current
            letters = []
            while parent[current] is not None:
                current, label = parent[current]
                letters.append(label)
            letters.reverse()
            source_prefix = "" if current == full else "f" + "a"*frames.index(current)
            replay = full
            for ch in source_prefix:
                replay = moves[ch == "f"](replay)
            assert replay == current and count(replay)>count(S)
            for label in letters:
                replay = moves[label](replay)
            assert replay == end and count(S & ~end) <= b
            return len(letters)
        for label, action in enumerate(moves):
            child = action(current)
            if count(child)>=minimum and child not in parent:
                parent[child] = current, label
                queue.append(child)
    raise AssertionError("no witness")


def replay(h):
    a, f = raw(h)
    p = 2*h+1
    K = (h-1)//2
    full = (1 << (2*p))-1
    F = f(full)
    S = F ^ (1 << (p+K))
    for b in range(K+1):
        if b < K:
            start = "f" + "a"*(h-1)
            word = "f" + ("a"*h + "f")*(h-2-2*b) + "a"*(h-b) + "f"
        else:
            start = "f" + "a"*(p-K)
            word = "f"
        active = full
        for ch in start:
            active = (a if ch == "a" else f)(active)
        assert count(active) == p
        for ch in word:
            active = (a if ch == "a" else f)(active)
        assert not (active & ~S)
        assert count(active ^ S) == b
        assert len(word) == max(1, h*h-(2*h+3)*b)


def audit_interval(max_h):
    # Iterate all local hulls, including hole patterns that may not be reachable.
    checked = 0
    for h in range(3, max_h+1, 2):
        p = 2*h+1
        K = (h-1)//2
        for width in range(h+1):
            for mask in range(1 << width):
                holes = {i for i in range(width) if mask >> i & 1}
                if len(holes)>K:
                    continue
                for c in range(width+1):
                    for D in range(-2*K-1, 2*K+2, 2):
                        d = c+D
                        mandatory = set(range(min(c,d)+1, max(c,d)-1, 2))
                        next_holes = holes | mandatory
                        if mandatory - holes:
                            next_holes.discard(d)
                        if len(next_holes)>K:
                            continue
                        nw = max(width,d)-min(0,d)
                        assert nw < p
                        assert nw-width <= 1+2*(len(next_holes)-len(holes))
                        checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-h", type=int, default=11)
    parser.add_argument("--interval-h", type=int, default=9)
    args = parser.parse_args()
    for h in range(3, args.max_h+1, 2):
        moves = raw(h)
        values = [solve(h, b, moves) for b in range((h+1)//2)]
        assert all(v == max(1,h*h-(2*h+3)*b) for b,v in enumerate(values))
        print("original BFS", h, values, flush=True)
    for h in range(3, 104, 2):
        replay(h)
    print("interval checks", audit_interval(args.interval_h))
    print("all candidate words replayed through h=103")


if __name__ == "__main__":
    main()
