"""Rebuild finite checks from source, then replay original transition words."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--full",action="store_true",help="use the longer exhaustive Python checks")
    cli.add_argument("--part",choices=("all","finite","routes"),default="all")
    opt = cli.parse_args()
    here = Path(__file__).resolve().parent
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    def run(cmd):
        print(" ".join(map(str,cmd)),flush=True)
        subprocess.run(cmd,check=True,cwd=here,env=env)
    if opt.part in ("all","finite"):
        with tempfile.TemporaryDirectory(prefix="cerny-finite-") as temp:
            for f in sorted(here.glob("*.cpp")):
                binary = Path(temp)/f.stem
                run([os.environ.get("CXX","c++"),"-std=c++17","-O3",f,"-o",binary])
                if f.stem=="twelve_nested_pool_check":
                    for j,g in ((2,2),(2,3),(2,4),(2,5),(3,2),(3,3)):
                        run([binary,str(j),str(g)])
                elif f.stem=="eleven_zero_pool_check":
                    for j,g in ((3,2),(3,3),(4,2)):
                        run([binary,str(j),str(g)])
                else:
                    run([binary])
    if opt.part in ("all","routes"):
        for f in sorted(here.glob("*_check.py")):
            extended = f.stem in ("marked_fibre_check","priced_ports_check","cycle_rank_entry_check","escape_route_check")
            run([sys.executable,f]+(["--all"] if opt.full and extended else []))


if __name__=="__main__":
    main()
