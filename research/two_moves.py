"""Check the rotating two-letter family in ordinary and charged subset graphs."""
from pathlib import Path
import csv
from clock_and_ports import retract, shortest, strong
from forced_excursions import excursion_cost
from quadratic_trips import principal_class_count

ROOT = Path(__file__).resolve().parent


def prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))


def main():
    with (ROOT / "two_moves.csv").open("w", newline="") as output:
        rows = csv.writer(output)
        rows.writerow(("block_size", "states", "base_reset", "whole_reset", "closed_cost_0",
                       "closed_cost_1", "strong", "unique_partition_pairs_checked"))
        for b in range(3, 16):
            u = tuple((q + 1 + (q == b-1)) % b for q in range(b))
            v = tuple((q + 1 + (q == 0)) % b for q in range(b))
            assert len(set(u)) == len(set(v)) == b-1
            doubled = retract([u, v], [u, v])
            L = (b-1)*(b-2)
            base = shortest([u, v])
            whole = shortest(doubled)
            left = excursion_cost(b, doubled, 0)
            right = excursion_cost(b, doubled, 1)
            assert (base, whole, left, right) == (L, L+1, L, L)
            sc = strong(doubled)
            pairs = 0
            if b >= 4 and prime(b-1):
                assert sc
                for x in range(2*b):
                    for y in range(x):
                        assert principal_class_count(doubled, x, y) == (2 if x//b == y//b else 1)
                        pairs += 1
            rows.writerow((b, 2*b, base, whole, left, right, sc, pairs))
            output.flush()
    print("Verified the reset thresholds, both excursion costs and the prime subfamily partitions.")


if __name__ == "__main__":
    main()
