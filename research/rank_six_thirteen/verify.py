#!/usr/bin/env python3
"""Verify archived evidence, optionally replay Lean or the local OMA guard."""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
here=Path(__file__).resolve().parent
rec=here/'receipts'
meta=json.loads((rec/'environment.json').read_text())
standard={'propext','Classical.choice','Quot.sound'}

def require(test,message):
    if not test:
        raise SystemExit(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def audit(s,name):
    require('error:' not in s and 'sorryAx' not in s,'Lean error in '+name)
    results=re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^]]*)\]",s)
    require(results,'missing axiom report '+name)
    for decl,items in results:
        require(set(x.strip() for x in items.split(',')) <= standard,'unexpected axiom in '+decl)
    return [x for x,_ in results]

def passed(v):
    require(v.get('verdict')=='accepted' and 'OMA guard: ok' in v.get('log',''),str(v)[:2400])
    require('OMA.solution' in audit(v['log'],'H1'),'wrong OMA target')

def integrity(base):
    entries=(here/'SHA256SUMS').read_text().splitlines()
    for line in entries:
        expect,path=line.split('  ',1)
        require(digest(here/path)==expect,'changed file '+path)
    for path,expect in meta['dependency_sha256'].items():
        require(digest(base/path)==expect,'different section 51 dependency '+path)
    print('Checked',len(entries),'archive files and',len(meta['dependency_sha256']),'section 51 files')
    v=json.loads((rec/'H1.json').read_text())
    passed(v)
    require((here/v['file']).stat().st_size<=512*1024,'file too large')
    with tempfile.TemporaryDirectory(prefix='rebuild-h1-') as folder:
        temp=Path(folder)
        shutil.copy2(here/'combine.py',temp/'combine.py')
        shutil.copytree(here/'lean',temp/'lean')
        subprocess.run([sys.executable,str(temp/'combine.py'),str(base)],check=True,stdout=subprocess.DEVNULL)
        require(digest(temp/v['file'])==digest(here/v['file']),'H1 file differs from proof sources')
    decls=[]
    for key in meta['modules']:
        decls+=audit((rec/(key+'.log')).read_text(),key)
    print('Recorded OMA guard accepted. Reconstructed identical H1 proof.')
    print('Recorded axiom reports',len(decls),'in',len(meta['modules']),'modules')
    for decl in ['RankSixFromThirteen.square','RankSixFromThirteen.parent','LongReturns.LowWord.remaining',
                 'LongReturns.LowWord.upperDrop','LongReturns.LowWord.half',
                 'LongReturns.LowWord.matched','LongReturns.LowWord.belowHalf','LongReturns.LowWord.residual']:
        require(decl in decls,'missing '+decl)
        print('  ',decl)

def replay(args,base):
    watch=args.watcher.resolve()
    template=Path(os.environ.get('OMA_FC',watch/'formal-conjectures')).resolve()
    checkout=Path(os.environ.get('OMA_CHECKER',watch/'checker')).resolve()
    env=os.environ.copy()
    if (watch/'elan/bin').is_dir():
        env['ELAN_HOME']=str(watch/'elan')
        env['PATH']=os.pathsep.join([str(watch/'bin'),str(watch/'elan/bin'),env['PATH']])
    for path,h in {**meta['checker_sha256'],**meta['ancestors_sha256']}.items():
        require(digest(checkout/path)==h,'different checker or reduction '+path)
    commit=subprocess.check_output(['git','rev-parse','HEAD'],cwd=template,text=True).strip()
    require(commit==meta['formal_conjectures_commit'],'wrong formal-conjectures commit')
    with tempfile.TemporaryDirectory(prefix='rank-six-13-') as folder:
        stage=Path(folder)
        fc=stage/'fc'
        shutil.copytree(template,fc,ignore=lambda p,fs:['packages'] if Path(p)==template/'.lake' else [])
        (fc/'.lake/packages').symlink_to(template/'.lake/packages',target_is_directory=True)
        env['OMA_FC']=str(fc)
        for d in ['tools','data']:
            shutil.copytree(checkout/d,stage/d)
        (stage/'reductions').mkdir()
        for d in [checkout,base]:
            for p in (d/'reductions').glob('Cerny*.lean'):
                shutil.copy2(p,stage/'reductions'/p.name)
        if args.official:
            rel=json.loads((rec/'H1.json').read_text())['file']
            (stage/'proofs').mkdir()
            shutil.copy2(here/rel,stage/rel)
            v=stage/'verdict.json'
            run=subprocess.run(['bash','tools/check.sh',rel,str(v)],cwd=stage,env=env)
            if v.exists():
                passed(json.loads(v.read_text()))
            run.check_returncode()
            require(v.exists(),'no OMA verdict')
            if args.save: shutil.copy2(v,args.save)
            print('Replayed OMA guard accepted')
        if not args.lean:
            return
        require('name = "OMAReductions"' in (fc/'lakefile.toml').read_text(),
                'Use --official --lean together to configure the OMA library.')
        (fc/'OMAReductions').mkdir(exist_ok=True)
        for f in (checkout/'reductions').glob('Cerny*.lean'):
            if ('reductions/'+f.name) not in meta['dependency_sha256']:
                shutil.copy2(f,fc/'OMAReductions'/('R_'+f.stem.replace('.','_')+'.lean'))
        obj='OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1'
        subprocess.run(['lake','build',obj],cwd=fc,env=env,check=True,stdout=subprocess.DEVNULL)
        build=stage/'build'
        build.mkdir()
        for root,names in [(base,meta['prerequisites']),(here,meta['modules'])]:
            for key in names:
                src=root/'lean'
                print('Compiling',key,flush=True)
                cmd=['lake','env','sh','-ec','export LEAN_PATH="$1:$LEAN_PATH";shift;exec "$@"',
                     'sh',str(build),'lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                     '-R',str(src),'-o',str(build/(key+'.olean')),str(src/(key+'.lean'))]
                p=subprocess.run(cmd,cwd=fc,env=env,capture_output=True,text=True)
                s=p.stdout+p.stderr
                require(not p.returncode,s)
                if root==here:
                    require(audit(s,key)==audit((rec/(key+'.log')).read_text(),key),'different axiom reports '+key)
        print('Lean replay passed')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,default=here.parent/'rank_six_windows')
    parser.add_argument('--watcher',type=Path,default=Path.home()/'Library/Application Support/CernyProofWatcher')
    parser.add_argument('--official',action='store_true')
    parser.add_argument('--lean',action='store_true')
    parser.add_argument('--save',type=Path,help='write the new OMA verdict outside the archive')
    args=parser.parse_args()
    base=args.base.resolve()
    integrity(base)
    if args.official or args.lean:
        replay(args,base)

