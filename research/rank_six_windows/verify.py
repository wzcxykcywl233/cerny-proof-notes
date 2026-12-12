#!/usr/bin/env python3
"""Check archive integrity or replay local Lean/LTS checks without submitting."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile

here = Path(__file__).resolve().parent
receipts = here / "receipts"
meta = json.loads((receipts / "environment.json").read_text())
main = ["FinalAll", "RankSixFromFourteen", "DistanceLayers", "ThirteenFrontier", "WordCost"]
extra = ["FivePointReturns", "RankSixBalance", "MixedStandalone", "MixedChecked", "MixedTables"]
tags = ["reduction", "H3", "H4", "H2"]
parent = "CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1"
sibling = "CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R3"

def require(test, message):
    if not test:
        raise SystemExit(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def report(v):
    require(v["verdict"] == "accepted" and "OMA guard: ok" in v["log"]
            and "sorryAx" not in v["log"], v.get("reason", "checker error") + "\n" + v["log"])
    print("accepted", v["file"], flush=True)

def audit(text, key):
    require("error:" not in text and "sorryAx" not in text, key + " has an error")
    found = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]", text)
    require(found, "missing axiom report for " + key)
    for name, axioms in found:
        require(set(x.strip() for x in axioms.split(",")) <=
                {"propext", "Classical.choice", "Quot.sound"}, "unexpected axiom in " + name)
    return [n for n, _ in found]

def integrity():
    count = 0
    for line in (here / "SHA256SUMS").read_text().splitlines():
        h, path = line.split("  ", 1)
        require(digest(here / path) == h, "hash changed: " + path)
        count += 1
    print("SHA256 files", count)
    for tag in tags:
        v = json.loads((receipts / (tag + ".json")).read_text())
        report(v)
        require((here / v["file"]).stat().st_size <= 512*1024, "oversize " + v["file"])
    for key in main + extra[2:]:
        print("Lean log", *audit((receipts / (key + ".log")).read_text(), key))

def replay(args):
    watch = args.watcher.resolve()
    template = Path(os.environ.get("OMA_FC", watch / "formal-conjectures")).resolve()
    checkout = Path(os.environ.get("OMA_CHECKER", watch / "checker")).resolve()
    env = os.environ.copy()
    if (watch / "elan/bin").is_dir():
        env["ELAN_HOME"] = str(watch / "elan")
        env["PATH"] = os.pathsep.join([str(watch / "bin"), str(watch / "elan/bin"), env["PATH"]])
    for src, h in {**meta["checker_sha256"], **meta["ancestors_sha256"]}.items():
        require(digest(checkout / src) == h, "different checker or ancestor: " + src)
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=template, text=True).strip()
    require(commit == meta["formal_conjectures_commit"], "wrong formal-conjectures revision")
    with tempfile.TemporaryDirectory(prefix="rank-six-replay-") as tmp:
        stage = Path(tmp)
        fc = stage / "fc"
        shutil.copytree(template, fc, ignore=lambda p, fs: ["packages"] if Path(p) == template/".lake" else [])
        (fc/".lake/packages").symlink_to(template/".lake/packages", target_is_directory=True)
        env["OMA_FC"] = str(fc)
        for part in ["tools", "data"]:
            shutil.copytree(checkout/part, stage/part)
        (stage/"reductions").mkdir()
        for f in (checkout/"reductions").glob("Cerny*.lean"):
            shutil.copy2(f, stage/"reductions"/f.name)
        for tag in tags:
            rel = json.loads((receipts/(tag+".json")).read_text())["file"]
            (stage/rel).parent.mkdir(exist_ok=True)
            shutil.copy2(here/rel, stage/rel)
            if args.official:
                verdict = stage/(tag+".json")
                p = subprocess.run(["bash","tools/check.sh",rel,str(verdict)],cwd=stage,env=env)
                if verdict.exists():
                    report(json.loads(verdict.read_text()))
                p.check_returncode()
        if not args.lean and not args.extra:
            return
        # The local verifier uses a formal-conjectures checkout with the OMA
        # library configured by check.sh. The Watcher already supplies this.
        if 'name = "OMAReductions"' not in (fc/"lakefile.toml").read_text():
            raise SystemExit("Run with --official and --lean together to stage the OMA library.")
        (fc/"OMAReductions").mkdir(exist_ok=True)
        for f in (checkout/"reductions").glob("Cerny*.lean"):
            shutil.copy2(f, fc/"OMAReductions"/("R_"+f.stem.replace(".","_")+".lean"))
        build = stage/"oleans"
        build.mkdir()
        for source, names, dep in [("lean",main,parent), ("auxiliary",extra,sibling)]:
            if not (args.lean if source == "lean" else args.extra):
                continue
            obj = "OMAReductions.R_"+dep.replace(".","_")
            subprocess.run(["lake","build",obj],cwd=fc,env=env,check=True,stdout=subprocess.DEVNULL)
            for key in names:
                print("compiling", key, flush=True)
                src = here / source
                cmd = ["lake","env","sh","-ec",
                       'export LEAN_PATH="$1:$LEAN_PATH"; shift; exec "$@"',
                       "sh",str(build),"lean","-j2"]
                if source == "lean":
                    cmd += ["-DautoImplicit=false","-DrelaxedAutoImplicit=false"]
                cmd += ["-R",str(src),"-o",str(build/(key+".olean")),str(src/(key+".lean"))]
                p = subprocess.run(cmd,cwd=fc,env=env,capture_output=True,text=True)
                log = p.stdout + p.stderr
                require(not p.returncode, log)
                if key in main or key in extra[2:]:
                    require(audit(log,key) == audit((receipts/(key+".log")).read_text(),key),
                            "different declarations checked for "+key)
                print("passed", key)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--watcher",type=Path,default=Path.home()/"Library/Application Support/CernyProofWatcher")
    parser.add_argument("--official",action="store_true",help="replay the local official checker in an isolated copy")
    parser.add_argument("--lean",action="store_true",help="compile the main modules")
    parser.add_argument("--extra",action="store_true",help="also compile the large auxiliary table proof")
    flags = parser.parse_args()
    integrity()
    if flags.official or flags.lean or flags.extra:
        replay(flags)

