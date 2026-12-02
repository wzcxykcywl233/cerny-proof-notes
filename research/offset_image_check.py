"""Compute both image-extension costs from raw rows, and replay optimal witnesses."""
import argparse
from collections import deque
import json
from math import gcd
from pathlib import Path


def size(mask):
    return bin(mask).count("1")


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rows(p, s):
    return (tuple((i // p) * p + (i + 1) % p for i in range(2 * p)),
            tuple([p + s] + list(range(1, p)) + [1] + list(range(1, p))))


def action(row):
    tables = []
    for start in range(0, len(row), 8):
        piece = [0]
        for y in row[start:start + 8]:
            bit = 1 << y
            piece += [v | bit for v in piece]
        tables.append(piece)

    def move(mask):
        result = 0
        for piece in tables:
            result |= piece[mask & 255]
            mask >>= 8
        return result
    return move


def bfs(edges, roots):
    parent = [-1] * len(edges)
    step = [-1] * len(edges)
    dist = [-1] * len(edges)
    queue = deque(roots)
    for i in queue:
        dist[i] = 0
    while queue:
        i = queue.popleft()
        for letter, dest in enumerate(edges[i]):
            if dist[dest] < 0:
                dist[dest] = dist[i] + 1
                parent[dest], step[dest] = i, letter
                queue.append(dest)
    return dist, parent, step


def reconstruct(tree, i):
    _, parent, step = tree
    letters = []
    while parent[i] >= 0:
        letters.append("af"[step[i]])
        i = parent[i]
    return i, "".join(reversed(letters))


def pure_price(Y, p, s):
    periodic = all((i - s) % p in Y for i in Y)
    return 1 + next(j for j in range(p)
                    if j not in Y and (not periodic or (j + 1) % p in Y))


def exact_price(node, p, s):
    lower_mask = (1 << p) - 1
    Y = set(points(node & lower_mask))
    upper = (node >> p).bit_length() - 1
    if upper < 0:
        return pure_price(Y, p, s)
    t = (upper - s) % p
    Z = {0} | {(i - t) % p for i in Y}
    if not s:
        return 1 + t if len(Z) == p else 1 + t + pure_price(Z, p, s)
    boundary = {i for i in Z if (i - s) % p not in Z}
    if len(Z) == p or boundary - {0} or (0 in boundary and 1 in Z):
        return 1 + t
    return 1 + t + pure_price(Z, p, s)


def verify(p, s, reports=False):
    raw = rows(p, s)
    moves = tuple(map(action, raw))
    full = (1 << (2 * p)) - 1
    masks = [full]
    indices = {full: 0}
    edges = []
    for mask in masks:
        pair = []
        for move in moves:
            dest = move(mask)
            if dest not in indices:
                indices[dest] = len(masks)
                masks.append(dest)
            pair.append(indices[dest])
        edges.append(pair)
    low = (1 << p) - 1
    expected = {full} | set(range(1, low))
    for t in range(p):
        upper = 1 << (p + (t + s) % p)
        expected.update(y | upper for y in range(low + 1) if not (y >> t & 1))
    assert expected == indices.keys()
    ranks = [size(mask) for mask in masks]
    layers = [[i for i, r in enumerate(ranks) if r == k] for k in range(p + 1)]
    # Proper reachable images are downward closed except for the empty set.
    below = [[] for _ in masks]
    for k in range(2, p + 1):
        for i in layers[k]:
            mask = masks[i]
            below[i] = [indices[mask ^ (1 << x)] for x in points(mask)]
    from_full = bfs(edges, [0])
    profiles, examples = [], []
    if s in (0, 1, p - 1):
        rt = min(from_full[0][i] for i in layers[1])
        predicted_rt = {0: p * (p - 1), 1: (p - 1) ** 2 + 1, p - 1: 3 * p - 4}
        assert rt == predicted_rt[s]
    d = gcd(p, s)

    def raw_replay(mask, word):
        for letter in word:
            row = raw["af".index(letter)]
            mask = sum(1 << y for y in {row[x] for x in points(mask)})
        return mask

    def certificate(target, end, tree):
        source, word = reconstruct(tree, end)
        root, prefix = reconstruct(from_full, source)
        assert root == 0 and raw_replay(full, prefix) == masks[source]
        assert raw_replay(masks[source], word) == masks[end]
        assert masks[end] & ~masks[target] == 0 and ranks[source] > ranks[target]
        return {"target": list(points(masks[target])), "source": list(points(masks[source])),
                "source_word_from_Q": prefix, "segment": word, "length": len(word),
                "end": list(points(masks[end]))}

    for k in range(1, p + 1):
        tree = bfs(edges, (i for i, r in enumerate(ranks) if r > k))
        distance = tree[0]
        assert all(j >= 0 for j in distance)
        best = list(range(len(masks)))
        for j in range(2, k + 1):
            for i in layers[j]:
                for sub in below[i]:
                    b = best[sub]
                    if distance[b] < distance[best[i]]:
                        best[i] = b
        target_i = max(layers[k], key=lambda i: distance[best[i]])
        target_e = max(layers[k], key=lambda i: distance[i])
        inc = distance[best[target_i]]
        exact = distance[target_e]
        profiles.append((inc, exact))
        for i in layers[k]:
            assert distance[i] == exact_price(masks[i], p, s)
        if s == 0:
            assert exact == (2 * p if k < p else p)
        if d == 1:
            inv = next(h for h in range(1, p) if h * s % p == 1)
            assert exact == (p + 2 if k <= inv else p)
        if s and d > 1:
            block = p // d
            predicted = p if k > p - block else p + (d if k % block == 0 else 2)
            assert exact == predicted, (p, s, k, inc, exact, predicted)
            for i in layers[k]:
                mask = masks[i]
                lower = mask & low
                upper = mask >> p
                if not upper:
                    continue
                t = (upper.bit_length() - 1 - s) % p
                label = lower | (1 << t)
                if label == low or any((label >> j ^ label >> ((j+s) % p)) & 1 for j in range(p)):
                    continue
                boundary = next(b for b in range(d)
                                if not label >> ((t+b) % p) & 1 and label >> ((t+b+1) % p) & 1)
                assert distance[i] == t + 2 + boundary
                if t == p - 1:
                    first_rise = next(b for b in range(d)
                                      if not label >> b & 1 and label >> ((b + 1) % p) & 1)
                    assert distance[best[i]] == p - s + first_rise + 2
        if reports:
            examples.append({"rank": k, "contained": certificate(target_i, best[target_i], tree),
                             "onto": certificate(target_e, target_e, tree)})
            if p == 6 and s == 3 and k == 2:
                target = indices[(1 << 2) | (1 << 8)]
                examples[-1]["specified"] = {"contained": certificate(target, best[target], tree),
                                              "onto": certificate(target, target, tree)}
                for src, word, effective in [((0,4,10), "faaafa", (2,)),
                                             ((1,4,6), "faafaaaaa", (2,8))]:
                    sm = sum(1 << x for x in src)
                    em = sum(1 << x for x in effective)
                    assert sm in indices and raw_replay(sm, word) == em
                assert (distance[best[target]], distance[target]) == (6, 9)
    assert max(v[0] for v in profiles) == (p + 2 if s else 2 * p)
    assert max(v[1] for v in profiles) == (p + max(2, d) if s else 2 * p)
    return {"p": p, "s": s, "proper_image_count": len(masks) - 1,
            "rank_profiles_inclusion_onto": profiles, "witnesses": examples}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-p", type=int, default=10)
    parser.add_argument("--single", nargs=2, type=int, metavar=("P", "S"))
    parser.add_argument("--witnesses", action="store_true")
    parser.add_argument("--json-file", type=Path)
    args = parser.parse_args()
    pairs = [tuple(args.single)] if args.single else [(p, s) for p in range(4, args.max_p + 1)
                                                      for s in range(p)]
    total = 0
    results = []
    for p, s in pairs:
        if p < 4 or not 0 <= s < p:
            parser.error("require p >= 4 and 0 <= s < p")
        report = verify(p, s, args.witnesses)
        total += report["proper_image_count"]
        results.append(report)
        if args.single:
            print(report["rank_profiles_inclusion_onto"])
    if args.json_file:
        args.json_file.write_text(json.dumps(results, indent=2) + "\n")
    print(f"{len(results)} tables, {total} proper reachable targets checked")


if __name__ == "__main__":
    main()
