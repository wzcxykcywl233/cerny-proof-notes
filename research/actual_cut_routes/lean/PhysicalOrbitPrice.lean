import MarkedPrices
import AbsorbingRoute

/-! A single positive word both locates the chosen representative and
acts by a permutation on all representatives at the stated raw price. -/
namespace PhysicalOrbitPrice
open Finset SaturatedRows PhysicalOrbitLayers MarkedPrices
variable {A I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

abbrev Window (A : Type*) (J : ℕ) := {u : List A // u.length ≤ J}
variable (M : DFA A Q) (e : I → Q) (c : Q → I)
def menu (J : ℕ) : DFA (Window A J) I where
  start := c M.start
  accept := ∅
  step i u := ret M e c u.val i

omit [Fintype Q] [DecidableEq Q] in
theorem fromOrbit (J : ℕ) (one : ∀ w : Window A J,Function.Injective (ret M e c w.val))
    (x y : I) (eq : label M e c J x=label M e c J y) :
    ∃ v : List (Window A J),v.length≤Fintype.card I-1 ∧ (menu M e c J).evalFrom x v=y := by
  classical
  let N:=menu M e c J
  let R : Finset I := univ.filter fun i => ∃ w : List (Window A J),N.evalFrom x w=i
  have meaning (i : I) : i∈R ↔ ∃ w : List (Window A J),N.evalFrom x w=i := by simp [R]
  have invariant (u : Window A J) (i : I) : i∈R ↔ ret M e c u i∈R := by
    have sub : R.image (ret M e c u.val) ⊆ R := by
      intro z hz
      obtain ⟨p,hp,rfl⟩:=mem_image.mp hz
      obtain ⟨w,rfl⟩:=(meaning p).mp hp
      exact (meaning _).mpr ⟨w++[u],by simp [DFA.evalFrom_of_append,N,menu]⟩
    have same : R.image (ret M e c u.val)=R :=
      Finset.eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ (one u)])
    constructor
    · intro mem;exact sub (mem_image_of_mem _ mem)
    · intro mem
      rw [←same] at mem
      obtain ⟨p,hp,hi⟩:=mem_image.mp mem
      exact (one u hi) ▸ hp
  have gen : Relation.EqvGen (orbitRel M e c J) x y := Quotient.exact eq
  have equiv : ∀ i k,Relation.EqvGen (orbitRel M e c J) i k → (i∈R ↔ k∈R) := by
    intro i k g
    induction g with
    | rel i k h =>
      obtain ⟨u,ul,rfl⟩:=h
      exact invariant ⟨u,ul⟩ i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  exact AbsorbingRoute.path N x y ((meaning y).mp ((equiv _ _ gen).mp ((meaning x).mpr ⟨[],rfl⟩)))

def up {j J : ℕ} (le : j≤J) (u : Window A j) : Window A J := ⟨u.val,u.property.trans le⟩

omit [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] in
theorem widen {j J : ℕ} (le : j≤J) (i : I) (w : List (Window A j)) :
    (menu M e c J).evalFrom i (w.map (up le))=(menu M e c j).evalFrom i w := by
  induction w generalizing i with
  | nil => rfl
  | cons u w ih => exact ih (ret M e c u.val i)

theorem boundedCost {B : Type*} (p : B → ℕ) (w : List B) (Z : ℕ)
    (bound : ∀ z∈w,p z≤Z) : cost p w ≤ w.length*Z := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have first:=bound x (by simp)
    have rem:=ih (fun z hm => bound z (by simp [hm]))
    simp only [cost_cons,List.length_cons,Nat.succ_mul];omega

theorem extra {J : ℕ} (u : Window A (J+1)) (t : ℕ) :
    t+u.val.length≤t+1+ ∑ s ∈ range J, (if s+1 < u.val.length then 1 else 0) := by
  classical
  let L:=u.val.length
  have room : L≤J+1:=u.property
  have num : (∑ s ∈ range J, (if s+1 < L then 1 else 0))=L-1 := by
    have filt : (range J).filter (fun s => s+1<L)=range (L-1) := by ext s;simp;omega
    rw [←Finset.sum_filter,filt];simp
  change t+L ≤ t+1+_
  rw [num];omega

theorem bill {J : ℕ} (w : List (Window A (J+1))) (t : ℕ) :
    cost (fun u : Window A (J+1) => t+u.val.length) w ≤
      w.length*(t+1)+ ∑ s ∈ range J,w.countP (fun u => decide (s+1 < u.val.length)) := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have hu:=extra u t
    simp only [cost_cons,List.length_cons,Nat.succ_mul,List.countP_cons]
    simp only [decide_eq_true_eq,Finset.sum_add_distrib] at *
    omega

theorem fromBudget (supply : ∀ L,Fintype.card I + ∑ j ∈ range L,(orbitCount M e c (j+1)-1) ≤ Fintype.card Q)
    (J t : ℕ) (one : ∀ w : Window A (J+1),Function.Injective (ret M e c w.val))
    (x y : I) (xy : label M e c (J+1) x=label M e c (J+1) y) :
    ∃ w : List (Window A (J+1)),(menu M e c (J+1)).evalFrom x w=y ∧
      cost (fun u : Window A (J+1) => t+u.val.length) w≤
        (Fintype.card I-1)*(t+1)+(Fintype.card Q-Fintype.card I) := by
  classical
  let R:=Fintype.card I
  have pos : 0<R:=Fintype.card_pos_iff.mpr ⟨x⟩
  let N:=menu M e c (J+1)
  let p (u : Window A (J+1)):=(R+1)^u.val.length
  obtain ⟨v,_,hv⟩:=fromOrbit M e c (J+1) one x y xy
  obtain ⟨w,hit,minim⟩:=choose N p x y ⟨v,hv⟩
  have sz:=MarkedPrices.charge N id (fun _ => true) p 1
    (fun _ _ => Nat.one_le_pow _ _ (by omega))
    (fun a b eq => ⟨[],eq,by simp⟩) x w minim
  have lt : w.length<R := by simpa [R] using sz
  have len : w.length≤R-1 := by omega
  have each (s : ℕ) (hs : s∈range J) :
      w.countP (fun u => decide (s+1 < u.val.length)) ≤ orbitCount M e c (s+1)-1 := by
    let j:=s+1
    have hj : j≤J+1 := by have hh:=mem_range.mp hs;omega
    let O:=orbit M e c j
    let _ : Fintype O:=Fintype.ofFinite O
    have hcount : orbitCount M e c j=Fintype.card O:=Nat.card_eq_fintype_card
    have low (a b : I) (same : label M e c j a=label M e c j b) :
        ∃ v : List (Window A (J+1)),N.evalFrom a v=b ∧ cost p v<(R+1)^(j+1) := by
      obtain ⟨v,vl,vh⟩:=fromOrbit M e c j (fun u => one (up hj u)) a b same
      refine ⟨v.map (up hj),(widen M e c hj a v).trans vh,?_⟩
      have bnd:=boundedCost p (v.map (up hj)) ((R+1)^j) (by
        intro z hz
        obtain ⟨u,_,rfl⟩:=List.mem_map.mp hz
        exact Nat.pow_le_pow_right (by omega) u.property)
      rw [List.length_map] at bnd
      have vsmall : v.length < R+1 := by change v.length≤R-1 at vl;omega
      have large:=Nat.mul_lt_mul_of_pos_right vsmall (show 0<(R+1)^j from pow_pos (by omega) _)
      rw [pow_succ,Nat.mul_comm ((R+1)^j) (R+1)]
      exact bnd.trans_lt large
    have tr:=MarkedPrices.charge N (label M e c j) (fun u => decide (j<u.val.length)) p ((R+1)^(j+1))
      (fun u hu => Nat.pow_le_pow_right (by omega) (by simpa using hu)) low x w minim
    change w.countP (fun u => decide (j < u.val.length)) ≤ orbitCount M e c j-1
    change w.countP _ +1 ≤ Fintype.card O at tr
    omega
  have sum:=sum_le_sum each
  have cap:=supply J
  have total:=bill w t
  have cheap:=Nat.mul_le_mul_right (t+1) len
  refine ⟨w,hit,?_⟩
  change w.length*(t+1)≤(Fintype.card I-1)*(t+1) at cheap
  omega

theorem bound (sc : ∀ x y : Q,∃ w : List A,M.evalFrom x w=y) (ein : Function.Injective e)
    (J t : ℕ) (one : ∀ w : Window A (J+1),Function.Injective (ret M e c w.val))
    (x y : I) (xy : label M e c (J+1) x=label M e c (J+1) y) :
    ∃ w : List (Window A (J+1)),(menu M e c (J+1)).evalFrom x w=y ∧
      cost (fun u : Window A (J+1) => t+u.val.length) w≤
        (Fintype.card I-1)*(t+1)+(Fintype.card Q-Fintype.card I) :=
  fromBudget M e c (budget M e c sc ein) J t one x y xy

theorem syncBound (hs : M.IsSynchronizing) (ein : Function.Injective e)
    (J t : ℕ) (one : ∀ w : Window A (J+1),Function.Injective (ret M e c w.val))
    (x y : I) (xy : label M e c (J+1) x=label M e c (J+1) y) :
    ∃ w : List (Window A (J+1)),(menu M e c (J+1)).evalFrom x w=y ∧
      cost (fun u : Window A (J+1) => t+u.val.length) w≤
        (Fintype.card I-1)*(t+1)+(Fintype.card Q-Fintype.card I) :=
  fromBudget M e c (syncBudget M e c hs ein) J t one x y xy

#print axioms bound
#print axioms syncBound
end PhysicalOrbitPrice
