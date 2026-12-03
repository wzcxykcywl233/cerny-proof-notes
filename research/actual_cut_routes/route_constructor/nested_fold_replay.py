"""Independent raw-letter replay for an arbitrary number of successive block quotients."""
import argparse
import json
from pathlib import Path
from paid_route import Table
from replay_examples import independent
from uniform_builder import UniformConstructor


def nested(levels, extra):
    r = 2**levels
    if extra < levels:
        raise ValueError("each gate needs its own physical position")
    n = r + extra
    f = list(range(r)) + [0] * extra
    rotation = [(q + 1) % r for q in f]
    step = list(range(n))
    step[0] = r
    step[r:-1] = range(r + 1, n)
    step[-1] = 0
    rows = {"f": f, "p": rotation, "a": step}
    for j in range(1, levels + 1):
        gate = f.copy()
        gate[n - levels + j - 1] = r >> j
        rows[f"gate{j}"] = gate
    return {"entry": "f", "letters": rows}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("levels", type=int)
    parser.add_argument("extra", type=int)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    r = 2**args.levels
    table = nested(args.levels, args.extra)
    report = UniformConstructor(Table(table)).run()
    independent(table, report)
    assert report["first_middle"] == args.extra - args.levels + 2
    assert report["slack"] == args.levels - 1
    blocks = [(k["input_blocks"], k["output_blocks"]) for k in report["layers"]]
    assert blocks == [(r >> j, r >> (j + 1)) for j in range(args.levels)]
    levels = report["backward_selected_levels"]
    frequencies = {j: levels.count(j) for j in range(1, args.levels + 1)}
    assert frequencies == {j: r >> j for j in range(1, args.levels + 1)}
    result = {"N": r + args.extra, "r": r, "d": report["first_middle"], "eta": report["slack"],
              "word_length": report["word_length"], "block_rounds": blocks, "uses": frequencies}
    print(json.dumps(result), flush=True)
    if args.output:
        args.output.mkdir(parents=True, exist_ok=True)
        path = args.output / f"nested_{r}_{args.extra}.json"
        path.write_text(json.dumps({"summary": result, "certificate": report}, indent=2) + "\n")


if __name__ == "__main__":
    main()
