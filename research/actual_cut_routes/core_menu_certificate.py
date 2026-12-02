"""Generate two small-rank counterexample CNFs and check their refutations.

Run with --solver /path/to/cadical to generate a textual RUP proof in a
temporary directory and to verify it with the independent standard C++ checker.
--cnf writes only the deterministic CNF. The output proof for five labels can
occupy 1.2 GB while checking. Integer coefficient lists are mathematical input.
"""
import argparse
from itertools import product
from pathlib import Path
import hashlib
import json
import os
import subprocess
import tempfile


def generate(n, depth, tests, path):
    rows = list(product(range(n), repeat=n))
    full = (1 << n) - 1
    size = [bin(s).count("1") for s in range(full + 1)]

    def action(row):
        out = [0]
        for s in range(1, full + 1):
            low = s & -s
            out.append(out[s ^ low] | (1 << row[low.bit_length() - 1]))
        return out

    images = [action(row) for row in rows]
    clauses = []
    reach = {}
    edge = {}
    variables = len(rows)

    def fresh():
        nonlocal variables
        variables += 1
        return variables

    def can(s, i):
        if (s, i) not in reach:
            reach[s, i] = fresh()
        return reach[s, i]

    def add(*clause):
        clauses.append(clause)

    for s in range(1, full + 1):
        for i in range(depth + 1):
            merge = can(s, i)
            if size[s] == 1:
                add(merge)
            elif i == 0:
                add(-merge)
            if i:
                add(-can(s, i - 1), merge)
            for x in range(n):
                sub = s ^ (1 << x)
                if s >> x & 1 and sub:
                    add(-merge, can(sub, i))
    add(-can(full, depth))
    add(rows.index(tuple(range(n))) + 1)
    add(can(3, 1))

    # Singletons have the same reset status at every time.
    def canonical(t):
        return 1 if size[t] == 1 else t

    for s in range(1, full + 1):
        if size[s] == 1:
            continue
        for t in range(1, full + 1):
            if size[t] > size[s]:
                continue
            t = canonical(t)
            if (s, t) in edge:
                continue
            z = fresh()
            edge[s, t] = z
            for i in range(depth):
                add(-z, -can(t, i), can(s, i + 1))
        for j, im in enumerate(images, 1):
            add(-j, edge[s, canonical(im[s])])

    # Restricted growth functions encode the set partitions.
    for p in rows:
        if p[0] != 0 or any(p[i] > 1 + max(p[:i]) for i in range(1, n)):
            continue
        k = max(p) + 1
        if k < 2:
            continue
        cp = action(p)
        for s in range(1, full + 1):
            if size[s] == k and size[cp[s]] == k:
                targets = {canonical(im[s]) for im in images if size[cp[im[s]]] < k}
                add(*(edge[s, t] for t in targets))
    for (s, t), z in edge.items():
        add(-z, *(j for j, im in enumerate(images, 1) if canonical(im[s]) == t))

    target = [fresh() for _ in range(n)]
    add(*target)
    for q in range(n):
        for i in range(n):
            add(-target[q], *(j for j, row in enumerate(rows, 1) if row[i] == q))
    for alpha, f in tests:
        assert len(alpha) == len(f) == n and all(type(c) is int for c in alpha + f)
        witnesses = [j for j, row in enumerate(rows, 1)
                     if sum(a * f[y] for a, y in zip(alpha, row)) != 0]
        for q in range(n):
            if sum(alpha) * f[q]:
                add(-target[q], *witnesses)
    with path.open("w") as out:
        out.write(f"p cnf {variables} {len(clauses)}\n")
        for clause in clauses:
            out.write(" ".join(map(str, clause)) + " 0\n")
    return variables, len(clauses)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("rank", type=int, choices=[4, 5])
    opt = ap.add_mutually_exclusive_group(required=True)
    opt.add_argument("--solver", help="CaDiCaL with textual LRAT support")
    opt.add_argument("--cnf", type=Path)
    args = ap.parse_args()
    here = Path(__file__).resolve().parent
    n = args.rank
    h = {4: 5, 5: 8}[n]
    tests = json.loads((here / f"core_tests_{n}.json").read_text())
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        cnf = args.cnf or work / "instance.cnf"
        counts = generate(n, h, tests, cnf)
        print(n, h, counts, hashlib.sha256(cnf.read_bytes()).hexdigest(), flush=True)
        if args.solver:
            checker = work / "check"
            subprocess.run([os.getenv("CXX", "c++"), "-O3", "-std=c++17", str(here/"rup_check.cpp"),
                            "-o", str(checker)], check=True)
            proof = work / "refutation.lrat"
            res = subprocess.run([args.solver, "--lrat", "--no-binary", str(cnf), str(proof)],
                                 stdout=subprocess.DEVNULL)
            if res.returncode != 20:
                raise SystemExit(f"solver status {res.returncode}")
            subprocess.run([str(checker), str(cnf), str(proof)], check=True)


if __name__ == "__main__":
    main()
