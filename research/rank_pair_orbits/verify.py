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
      "LongReturns.Window57.thin",
      "LongReturns.Window57.elevenFrom78",
      "LongReturns.Row56.dynamicPair",
      "LongReturns.Window57.threeSix",
      "LongReturns.Window57.tenAcross",
      "LongReturns.Window57.twoOrbits",
      "LongReturns.Window57.closedPrice",
      "LongReturns.Window55.pairOrDoubleExit",
      "LongReturns.Prices56.nineCosts",
      "LongReturns.Window57.quotient9",
      "LongReturns.Window57.pay",
      "LongReturns.Seven56.middleTrap",
      "LongReturns.OrbitWindow.late57",
      "LongReturns.Window57.lift57",
      "LongReturns.Window57.elevenFrom77",
      "LongReturns.Window57.elevenFrom76",
      "LongReturns.Row56.switchOrCell",
      "LongReturns.Window57.switchPrice75",
      "LongReturns.Window57.elevenFrom75",
      "LongReturns.Row56.risePairAt",
      "LongReturns.SplitWindow.lateSwitch",
      "LongReturns.Window57.smallNine",
      "LongReturns.Window57.bottom74",
      "LongReturns.Window57.large74",
      "LongReturns.Window57.table74",
      "LongReturns.Window57.fromTen",
      "LongReturns.Window57.short74",
      "LongReturns.Window57.elevenFrom74",
      "LongReturns.Window57.permutationPrice",
      "LongReturns.Window57.strongPermutationPrice",
      "LongReturns.Window57.strongQuotientHalf",
      "LongReturns.Window57.strongNineToSix",
      "LongReturns.SquareBarrier.barrier",
      "LongReturns.Frontier57.reduce"
]
    check(combined == reports['Frontier57'],'different combined checks')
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
    with tempfile.TemporaryDirectory(prefix='pair-orbits-') as td:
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
