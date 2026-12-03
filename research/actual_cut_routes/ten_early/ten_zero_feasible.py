"""Filter two necessary physical constraints on a depth-zero six-point row."""
import itertools
import pathlib
import sys

def possible(line, middle_length):
    family, _, _, entry, _, _, weights = line.split(";")
    row = tuple(map(int, entry))
    sizes = tuple(map(int, weights))
    if any(row.count(i) > sizes[i] for i in range(6)):
        return False
    if middle_length < 2:
        return True
    perms = list(itertools.permutations(range(5)))
    known = [perms[int(code)] for code in family.split(",") if code]
    # The actual rows f²|T and f³|T belong to G_1. They generate f|T=b.
    for i in range(5):
        orbit = {i}
        for _ in range(5):
            orbit |= {p[x] for p in known for x in orbit}
        if row[i] not in orbit:
            return False
    return True

if __name__ == "__main__":
    j, input_path, output_path = sys.argv[1:]
    data = pathlib.Path(input_path).read_text().splitlines()
    keep = [s for s in data if possible(s, int(j))]
    pathlib.Path(output_path).write_text("".join(s + "\n" for s in keep))
    print(f"{len(keep)} of {len(data)} physically possible residual rows")
