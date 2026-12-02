"""Check two-ended cheapest rank drops directly over the original transitions."""
from heapq import heappop, heappush


def compose(first, second):
    return tuple(second[x] for x in first)


def cheapest_outcomes(start, letters, left):
    """Dijkstra on actual transformations, with extensions restricted to one end."""
    target_rank = len(set(start))
    distances = {start: 0}
    queue = [(0, start)]
    best = None
    outcomes = set()
    while queue:
        price, current = heappop(queue)
        if best is not None and price > best:
            break
        if price != distances[current]:
            continue
        if len(set(current)) < target_rank:
            best = price
            outcomes.add(current)
            continue
        for symbol, cost in letters:
            nxt = compose(symbol, current) if left else compose(current, symbol)
            candidate = price + cost
            if candidate < distances.get(nxt, float("inf")):
                distances[nxt] = candidate
                heappush(queue, (candidate, nxt))
    assert outcomes
    return best, outcomes


def verify(n, rotation_price, gate_price, run_dijkstra):
    identity = tuple(range(n))
    rotate = tuple((x + 1) % n for x in identity)
    gate = identity[:-1] + (0,)
    letters = [(rotate, rotation_price), (gate, gate_price)]
    current = identity
    total = stages = 0
    roots = set(identity)
    g = 1
    while g < n:
        pivot = 2 * g - 2
        for j in range(n // (2 * g)):
            source = (pivot - (2 * j + 1) * g) % n
            destination = (pivot - 2 * j * g) % n
            align = g - 1 if j == 0 else 3 * g - 1
            dword = [gate] + ([rotate] * (n - 1) + [gate]) * (g - 1)
            right = current
            leftword = identity
            for letter in [rotate] * align + dword:
                right = compose(right, letter)
            for letter in dword + [rotate] * align:
                leftword = compose(leftword, letter)
            left = compose(leftword, current)
            roots.remove(source)
            expected = tuple(
                (min(roots, key=lambda z: (z - x) % n) - destination) % n
                for x in identity
            )
            assert right == left == expected
            price = ((g - 1) * (n - 1) + align) * rotation_price + g * gate_price
            if run_dijkstra:
                for side in (True, False):
                    assert cheapest_outcomes(current, letters, side) == (price, {expected})
            current = expected
            total += price
            stages += 1
        g *= 2
    d = n.bit_length() - 1
    rotations = ((d - 2) * n * n) // 2 + (d - 1) * n + 2
    gates = d * n // 2
    assert total == rotation_price * rotations + gate_price * gates
    assert stages == n - 1
    print(f"n={n} costs=({rotation_price},{gate_price}) stages={stages} "
          f"rotations={rotations} gates={gates} total={total} "
          f"check={'raw Dijkstra' if run_dijkstra else 'word replay'}")


def verify_tiled_route(n, factor, a_price, b_price):
    """Run the whole relaxed route and compare every segment with both end minima."""
    identity = tuple(range(n))
    rotate = tuple((x + 1) % n for x in identity)
    gate = identity[:-1] + (0,)
    letters = [(rotate, a_price), (gate, b_price)]
    current = identity
    roots = set(identity)
    pivot = 0
    total = 0
    max_ratio = 1.0
    levels = 0

    def chase(x, y, g):
        nonlocal pivot, current, total, max_ratio
        points = sorted(set(current))
        left_prices = []
        right_prices = []
        for i, state in enumerate(points):
            next_state = points[(i + 1) % len(points)]
            gap = (next_state - state) % n
            right_prices.append(gap * b_price
                                + ((gap - 1) * (n - 1) + n - 1 - state) * a_price)
            fiber = [z for z in identity if current[z] == state]
            ends = [z for z in fiber if current[(z + 1) % n] != state]
            assert len(ends) == 1
            left_prices.append(len(fiber) * b_price
                               + ((len(fiber) - 1) * (n - 1) + (ends[0] + 1) % n)
                               * a_price)
        cheapest = min(left_prices + right_prices)
        if n <= 8:
            assert cheapest == min(cheapest_outcomes(current, letters, side)[0]
                                   for side in (True, False))
        # For the antipodal final pair choose its less expensive direction.
        if 2 * g == n and (x - pivot) % n < (y - pivot) % n:
            x, y = y, x
        align = n - 1 - (x - pivot) % n
        price = (align + (g - 1) * (n - 1)) * a_price + g * b_price
        if g == 1:
            assert price == cheapest
        else:
            assert (price - cheapest) * (n - 1) <= 2 * (factor + 1) * cheapest
        assert all((z - x) % n >= g for z in roots if z != x)
        if n <= 16:
            word = [rotate] * align + [gate] + ([rotate] * (n - 1) + [gate]) * (g - 1)
            raw = current
            for i, letter in enumerate(word, 1):
                raw = compose(raw, letter)
                assert len(set(raw)) == len(roots) - (i == len(word))
        roots.remove(x)
        pivot = y
        current = tuple((min(roots, key=lambda z: (z - i) % n) - pivot) % n for i in identity)
        if n <= 16:
            assert raw == current
        total += price
        max_ratio = max(max_ratio, price / cheapest)

    # The exact first scale.
    for j in range(n // 2):
        chase((-2 * j - 1) % n, (-2 * j) % n, 1)
    g = 2
    while g < n:
        levels += 1
        width = min(factor * g, n)
        initial = pivot
        for round_id in range(width // g - 1):
            for j in reversed(range(n // width)):
                x = (initial + j * width + round_id * g) % n
                chase(x, (x + g) % n, g)
        g = width
    bound = (1 + levels) * n * ((n - 1) * a_price + b_price)
    assert len(roots) == 1 and total <= bound
    print(f"approx n={n} F={factor} costs=({a_price},{b_price}) "
          f"levels={levels} local_max={max_ratio:.4f} total={total} bound={bound}")


if __name__ == "__main__":
    for size in (2, 4, 8):
        for prices in ((1, 1), (2, 3), (5, 1)):
            verify(size, *prices, True)
    for size in (16, 32):
        verify(size, 1, 1, False)
    for size, factor in ((8, 2), (16, 2), (32, 4), (64, 4), (128, 8)):
        for prices in ((1, 1), (2, 3)):
            verify_tiled_route(size, factor, *prices)

