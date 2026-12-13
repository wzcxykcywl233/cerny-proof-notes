#!/usr/bin/env python3
"""Check sources, dependency hashes and archived reports. Optionally replay Lean."""
import argparse, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent
meta = json.loads((here/'receipts/environment.json').read_text())
standard = {'propext', 'Classical.choice', 'Quot.sound'}

def check(ok, reason):
    if not ok:
        raise SystemExit(reason)

def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def audit(log, key):
    check(not re.search(r'sorryAx|error(?:\([^)]*\))?:', log), 'Lean failure in '+key)
    entries = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]", log)
    check(entries, 'missing report for '+key)
    for name, axioms in entries:
        check(set(x.strip() for x in axioms.split(',')) <= standard, 'axioms in '+name)
    return [name for name, _ in entries]

def inspect(base):
    entries = (here/'SHA256SUMS').read_text().splitlines()
    files = set()
    for row in entries:
        expected, name = row.split('  ', 1)
        check(hash_file(here/name) == expected, 'changed '+name)
        files.add(name)
    check(files == {str(p.relative_to(here)) for p in here.rglob('*') if p.is_file()
                   and p.name not in ('SHA256SUMS','.DS_Store') and '__pycache__' not in p.parts},
          'archive file list differs')
    sources = {}
    for key, dep in meta['prerequisites'].items():
        prereq_imports = re.findall(r'^import (\S+)',(base/dep['path']).read_text(),re.M)
        check(all(d in sources or d=='Mathlib' or (d.startswith('OMAReductions.') and
                  d.split('.')[-1]+'.lean' in meta['oma_sources']) for d in prereq_imports),
              'prerequisite import order for '+key)
        sources[key] = base/dep['path']
        check(hash_file(sources[key]) == dep['sha256'], 'changed dependency '+key)
    reports = {}
    for key in meta['modules']:
        sources[key] = here/'lean'/(key+'.lean')
        raw = sources[key].read_text()
        code = re.sub(r'/-[\s\S]*?-/|--[^\n]*', '', raw)
        check(not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',code), 'inspect '+key)
        imports = re.findall(r'^import (\w+)',raw,re.M)
        check(all(d in sources and d != key for d in imports), 'import order for '+key)
        reports[key] = audit((here/'receipts'/(key+'.log')).read_text(),key)
    check({p.stem for p in (here/'lean').glob('*.lean')} == set(reports), 'unexpected module')
    combined = [
      "LongReturns.Seven56.strictHall",
      "LongReturns.Seven56.matchAway",
      "LongReturns.Seven56.atMostTwo",
      "LongReturns.Seven56.regular",
      "LongReturns.Seven56.cutEdge",
      "LongReturns.Seven56.noTwins",
      "LongReturns.Seven56.transversal",
      "LongReturns.Seven56.selectShape",
      "LongReturns.Seven56.testEdge",
      "LongReturns.Seven56.twoWords",
      "LongReturns.Row56.switchPrice",
      "LongReturns.Prices56.elevenTwo",
      "LongReturns.Prices56.eleven",
      "LongReturns.Seven56.withThree14",
      "LongReturns.Seven56.middleDouble",
      "LongReturns.OrbitWindow.late56Plus",
      "LongReturns.Seven56.elevenFrom83",
      "LongReturns.Seven56.fullRow",
      "LongReturns.Seven56.withThree12",
      "LongReturns.Seven56.elevenFrom82",
      "LongReturns.Frontier56.twelveFrom143",
      "LongReturns.Frontier56.thirteenFrom207",
      "LongReturns.Frontier56.fourteenFrom281",
      "LongReturns.Frontier56.payOne",
      "LongReturns.Frontier56.payTwo",
      "LongReturns.Seven56.outer56",
      "LongReturns.Seven56.holes",
      "LongReturns.Seven56.weighted56",
      "LongReturns.Seven56.selectWeighted",
      "LongReturns.Seven56.threeExtra",
      "LongReturns.Prices56.elevenExtraTwo",
      "LongReturns.Prices56.elevenExtra",
      "LongReturns.Seven56.withThreePlus",
      "LongReturns.OrbitWindow.late56Final",
      "LongReturns.Seven56.elevenFrom80",
      "LongReturns.Seven56.rebate",
      "LongReturns.Row56.oneHole",
      "LongReturns.Window55.nineCell",
      "LongReturns.Window55.starPair",
      "LongReturns.Seven56.depths79",
      "LongReturns.Seven56.elevenFrom79",
      "LongReturns.Frontier56.extraOne",
      "LongReturns.Frontier56.extraTwo",
      "LongReturns.Frontier56.reduce"
]
    check(combined == reports['Frontier56'],'different combined checks')
    check('LongReturns.Seven56.pending88' in reports['Close88'], 'missing Pending88')
    check('LongReturns.Seven56.depth88' in reports['Close88'], 'missing depth88')
    check('LongReturns.Boundary78.from78' in reports['ThreeLeft'], 'missing conditional reduction')
    check('LongReturns.Boundary78.lastFour' in reports['ThreeLeft'], 'missing 78-state subcase')
    print('Checked',len(entries),'archive files,',len(meta['prerequisites']),'prerequisites,',
          len(reports),'new modules and',sum(map(len,reports.values())),'axiom reports')
    return sources, reports

def replay(args, sources, reports):
    watch = args.watcher.resolve()
    fc = args.fc.resolve() if args.fc else Path(os.environ.get('OMA_FC',watch/'formal-conjectures')).resolve()
    env = os.environ.copy()
    if (watch/'elan/bin').is_dir():
        env['ELAN_HOME'] = str(watch/'elan')
        env['PATH'] = os.pathsep.join([str(watch/'bin'),str(watch/'elan/bin'),env['PATH']])
    check((fc/'lean-toolchain').read_text().strip() == meta['lean'], 'different Lean toolchain')
    obj = 'R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1'
    check((fc/'.lake/build/lib/lean/OMAReductions'/(obj+'.olean')).exists(),
          'Provide --fc with the prepared Formal Conjectures project, see README.md')
    for name, expected in meta['oma_sources'].items():
        check(hash_file(fc/'OMAReductions'/name) == expected,'different OMA source '+name)
    with tempfile.TemporaryDirectory(prefix='rank-odd-') as td:
        src, build = Path(td)/'src', Path(td)/'build'
        src.mkdir()
        build.mkdir()
        # Resolve Lake's environment once. Each module then runs in a fresh Lean process.
        lean_path = subprocess.check_output(['lake','env','printenv','LEAN_PATH'],
                                          cwd=fc, env=env, text=True).strip()
        lean = subprocess.check_output(['lake','env','which','lean'],cwd=fc,env=env,text=True).strip()
        env['LEAN_PATH'] = os.pathsep.join([str(build), lean_path])
        for key, path in sources.items():
            target = src/(key+'.lean')
            shutil.copy2(path,target)
            print('Compiling',key,flush=True)
            cmd = [lean,'-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                   '-R',str(src),'-o',str(build/(key+'.olean')),str(target)]
            run = subprocess.run(cmd,cwd=fc,env=env,text=True,capture_output=True)
            log = run.stdout+run.stderr
            check(run.returncode==0,log)
            if key in reports:
                check(audit(log,key)==reports[key],'different reports for '+key)
        print('Lean replay passed')

if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,default=here.parent)
    parser.add_argument('--watcher',type=Path,default=Path.home()/'Library/Application Support/CernyProofWatcher')
    parser.add_argument('--fc',type=Path)
    parser.add_argument('--lean',action='store_true')
    args = parser.parse_args()
    sources, reports = inspect(args.base.resolve())
    if args.lean:
        replay(args, sources, reports)
