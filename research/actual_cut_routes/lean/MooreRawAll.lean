import TerminalOutside
import TerminalEntry
/-! Whole physical DFA, arbitrary transient states and arbitrary alphabet.
The short window hypothesis involves only the ranks of the raw words. -/
namespace MooreRawAll
open Finset SaturatedRaw
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q]

def threshold (h : ℕ) := 2^(2*h+1)-h-1
theorem mono : Monotone threshold:=by
  apply monotone_nat_of_le_succ
  intro n
  change 2^(2*n+1)-n-1≤2^(2*(n+1)+1)-(n+1)-1
  have grow : 2^(2*(n+1)+1) = 2^(2*n+1)*4:=by
    rw [show 2*(n+1)+1=2*n+1+2 by omega,Nat.pow_add 2 (2*n+1) 2]
  rw [grow]
  have pos : 0<2^(2*n+1):=pow_pos (by decide) _
  omega

def budget (e r t : ℕ) := 2*r*(3*e+3*r*(t+1))+2*r*(e+1+t)
theorem monoBudget {e k : ℕ} (h : e≤k) (r t : ℕ) : budget e r t≤budget k r t:=by
  unfold budget;gcongr

theorem absorbBudget (N r t : ℕ) (size : r≤N) : r*(N-1)≤budget (N-r) r t:=by
  have interval : r≤r*(t+1):=by rw [Nat.mul_succ];omega
  have lim : N-1≤2*(3*(N-r)+3*r*(t+1)):=by
    rw [show 3*r*(t+1)=3*(r*(t+1)) by ring]
    omega
  have bound:=Nat.mul_le_mul_left r lim
  rw [show r*(2*(3*(N-r)+3*r*(t+1)))=2*r*(3*(N-r)+3*r*(t+1)) by ring] at bound
  exact bound.trans (Nat.le_add_right ..)

theorem table (M : DFA A Q) (v : List A) (D : ℕ)
    (sync : M.IsSynchronizing)
    (short : ∀u : List A,u.length≤D → (img M (v++u++v)).card=(img M v).card)
    (room : Fintype.card Q-(img M v).card-D+2 ≤ D+1)
    (large : let η:=Fintype.card Q-(img M v).card-D; 2^(2*η+1)-η-1<D+1) :
    ∃w : List A,M.IsSynchronizingWord w ∧
      w.length ≤ 2*v.length+budget (Fintype.card Q-(img M v).card) (img M v).card v.length :=by
  classical
  obtain ⟨s,z,reset⟩:=sync
  let C:=univ.filter (fun q => ∃ u : List A,M.evalFrom z u=q)
  have mem (q : Q) : q∈C ↔ ∃u : List A,M.evalFrom z u=q:=by simp [C]
  have zc : z∈C:=(mem _).mpr ⟨[],rfl⟩
  let z' : ↑C:=⟨z,zc⟩
  have closed : TerminalTable.closed M C:=by
    intro q qc u;obtain ⟨w,rfl⟩:=(mem q).mp qc
    exact (mem _).mpr ⟨w++u,DFA.evalFrom_of_append ..⟩
  let T:=TerminalTable.restrict M C z' closed
  have ev (q : ↑C) (w : List A) : (T.evalFrom q w).val=M.evalFrom q.val w :=
    TerminalTable.eval M C z' closed w q
  have synT : T.IsSynchronizing:=⟨s,z',fun q => Subtype.ext ((ev q s).trans (reset _))⟩
  have scT (x y : ↑C) : ∃u : List A,T.evalFrom x u=y:=by
    obtain ⟨u,suf⟩:=(mem _).mp y.property
    exact ⟨s++u,Subtype.ext ((ev x _).trans (by rw [DFA.evalFrom_of_append,reset,suf]))⟩
  have cardeq:=TerminalTable.card M C z' closed v
  change (img T v).card=_ at cardeq
  let R:=img M v
  let P:=C.image (fun q => M.evalFrom q v)
  have rc:=card_le_univ R
  have cc:=card_le_univ C
  by_cases inside : P=R
  · have eq : (img T v).card=R.card:=cardeq.trans (congrArg card inside)
    have comp : Fintype.card ↑C-(img T v).card≤Fintype.card Q-R.card:=by
      rw [Fintype.card_coe,eq];omega
    have eta : Fintype.card ↑C-(img T v).card-D≤Fintype.card Q-R.card-D:=by omega
    have loc:=MooreRawStrong.table T v D scT synT (TerminalTable.short M C z' closed v D short)
      (by change Fintype.card Q-R.card-D+2≤D+1 at room;omega)
      ((mono eta).trans_lt large)
    obtain ⟨w,⟨x,wins⟩,cost⟩:=loc
    have contained (q : Q) : M.evalFrom q v∈C:=by
      have h : M.evalFrom q v∈R:=mem_image_of_mem _ (mem_univ q)
      rw [←inside] at h
      obtain ⟨a,ha,hit⟩:=mem_image.mp h;exact hit ▸ closed a ha v
    have actual (q : Q) : M.evalFrom q (v++w)=x.val:=by
      let q' : ↑C:=⟨_,contained q⟩
      exact (DFA.evalFrom_of_append ..).trans ((ev q' w).symm.trans (congrArg Subtype.val (wins q')))
    rw [Nat.add_assoc] at cost
    change w.length≤v.length+budget _ _ _ at cost
    rw [eq] at cost
    rw [eq] at comp
    have lim:=monoBudget comp R.card v.length
    exact ⟨v++w,⟨x.val,actual⟩,by rw [List.length_append];change _≤2*v.length+budget (Fintype.card Q-R.card) R.card v.length;omega⟩
  · have extra:=TerminalOutside.excess M C closed v D z zc (fun q => ⟨s,reset q⟩) short inside
    have single : P.card≤1:=by
      by_contra! several
      have lim:=TerminalTable.depth M C z' closed v D synT short several
      change C.card-P.card≤Fintype.card Q-R.card-D at extra
      change D≤C.card-P.card at lim
      change Fintype.card Q-R.card-D+2≤D+1 at room
      omega
    obtain ⟨w,done,cost⟩:=TerminalEntry.finish M C z zc closed (fun q => ⟨s,reset q⟩) v single
    exact ⟨w,done,cost.trans (Nat.add_le_add_left (absorbBudget _ _ _ rc) _)⟩

#print axioms table
end MooreRawAll
