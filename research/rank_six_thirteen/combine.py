"""Generate the 13-state proof in the OMA single-file format."""
from pathlib import Path
import sys, re
here=Path(__file__).resolve().parent
base = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent / 'rank_six_windows'
src = here / 'lean' if (here / 'lean').is_dir() else here
def extract(f,a,b):
    return '\n'.join(f.read_text().splitlines()[a-1:b]).strip()+'\n\n'
def old(i,a,b):
    return extract(next((base/'proofs').glob(f'*.H{i}.lean')),a,b)
def new(n):
    s=(src/(n+'.lean')).read_text()
    s=re.sub(r'^(?:import |#print ).*\n','',s,flags=re.M)
    s=s.replace('/-!', '/-').replace('FiveWindow.Pentagon','Pentagon')
    s=s.replace('letI : Nontrivial (V 0)', 'let _ : Nontrivial (V 0)')
    s=s.replace('simp [Fin.sum_univ_three] at hzero','simp at hzero')
    return s.strip()+'\n\n'
parent = 'CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H1.R1'
s=old(2,1,2)+'''/-!
# Thirteen states with a six-image letter

All prices count original letters. This proof uses the weighted return,
coloring and physical pool estimates of cerny-proof-notes by @wzcxykcywl233,
sections 50 and 51. The short ball and exit tools come from R1.H1.R1.H2.R3,
including the shortest-exit argument by @neiam00. The scalar constraint
adapts the short fiber collision argument. The new steps include transport
of a five-cycle, a two-point cover obstruction, and direct triple compression
when the cheap group preserves the obstructing pair.
-/
namespace LongReturns
'''
s+=old(2,14,4682)+old(2,4936,5723)+'end OddRoute\n\n'
s+=extract(base/'lean'/'ThirteenFrontier.lean',15,49)+'end ThirteenOdd\n\n'
s+=old(4,578,777)+'end Pentagon\n\n'+old(4,849,980)+'end LongReturns\n\n'
for m in 'EarlyGraph EarlyCycle EarlyClose DepthFour Crossed FourSteps FullThree WeightedFour TargetRoute TightPair ThirteenStrong'.split():
    s+=new(m)
s+='theorem OMA.solution : OMA.R_'+parent.replace('.','_')+'''.H1 := by
  intro α Q inst dec M n hs reach _ _ _ a rank _ _ _
  rw [n]
  exact LongReturns.ThirteenStrong.strong M hs a rank n reach
'''
f=here/'proofs'/(parent+'.H1.lean')
f.parent.mkdir(exist_ok=True)
f.write_text(s)
print(f,f.stat().st_size)
assert f.stat().st_size<=512*1024

