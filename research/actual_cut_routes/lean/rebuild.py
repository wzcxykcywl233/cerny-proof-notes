"""Compile these modules from source in topological order.

Start in the matching formal-conjectures/mathlib Lake environment. The existing
LEAN_PATH must also contain compiled dependencies from sections 46 through 49.
The output directory should be an empty directory supplied by the caller.
"""
import argparse
import os
from pathlib import Path
import subprocess


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("output",type=Path)
    args.add_argument("targets",nargs="*",help="optional module stems, with their local dependencies")
    opt = args.parse_args()
    here = Path(__file__).resolve().parent
    output = opt.output.resolve()
    output.mkdir(exist_ok=True,parents=True)
    if any(output.iterdir()):
        raise SystemExit("Use an empty output directory for this rebuild.")
    sources = {p.stem:p for p in here.glob("*.lean")}
    done = set()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output),env.get("LEAN_PATH","")])
    def build(m):
        if m in done:
            return
        f = sources[m]
        for line in f.read_text().splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    if dep in sources:
                        build(dep)
        subprocess.run(["lean","-R",str(here),"-o",str(output/(m+".olean")),str(f)],
                       check=True,env=env)
        done.add(m)
    for name in opt.targets or sorted(sources):
        build(name)
    print("Built",len(done),"local modules from source.")
if __name__ == "__main__":
    main()
