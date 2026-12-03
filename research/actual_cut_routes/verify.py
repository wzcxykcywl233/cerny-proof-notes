"""Replay the section's independent raw-table and finite checks."""
import argparse
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def run(cmd):
    print(" ".join(str(part) for part in cmd),flush=True)
    subprocess.run(cmd,cwd=HERE,check=True,env={**os.environ,"PYTHONDONTWRITEBYTECODE":"1"})

if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--eleven",action="store_true",help="also compile and run the long C++ branch audits")
    ap.add_argument("--ten",action="store_true",help="also compile and run the long ten-state C++ branch audits")
    ap.add_argument("--cores",action="store_true",help="audit common six-point menus in C++ and independently in Python")
    ap.add_argument("--solver",help="also produce and independently verify the four and five point LRAT proofs")
    opt=ap.parse_args()
    for f in ("bounded_returns_check.py","cut_curve.py","interval_cut_frontier.py","innovation_cost_check.py",
              "threshold_blocks.py","transversal_prices.py","rank_seven_check.py","two_pass_check.py",
              "physical_star_check.py","hidden_quotient_check.py","two_sided_window_check.py",
              "coarse_window_check.py","four_coordinates_check.py","saturation_audit/saturated_route_check.py",
              "near_cases/rail_types_check.py","near_cases/simultaneous_rail_types.py","near_cases/three_source_examples.py"):
        run([sys.executable,"-B",f])
    if opt.eleven:
        for f in ("eleven_shallow/replay.sh","eleven_one/d1_replay.sh","eleven_deep/d2_deep_replay.sh"):
            run(["sh",f])
    if opt.ten:
        for f in ("ten_early/ten_zero_replay.sh","ten_early/ten_one_shallow_replay.sh",
                  "ten_early/ten_one_two_replay.sh","ten_early/ten_one_deep_replay.sh","ten_late/replay.sh"):
            run(["sh",f])
    if opt.cores:
        for f in ("return_cores/core_replay.sh","return_cores/six_menu_replay.sh"):
            run(["sh",f])
    if opt.solver:
        for k in (4,5):
            run([sys.executable,"-B","core_menu_certificate.py",str(k),"--solver",opt.solver])
