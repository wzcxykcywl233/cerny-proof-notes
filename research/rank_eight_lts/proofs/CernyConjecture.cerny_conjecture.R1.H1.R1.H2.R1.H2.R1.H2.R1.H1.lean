import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Paying for odd sizes at the last pair

A shortest odd obstruction to two-colouring has odd cardinality. Each
even step in the colouring argument is therefore free. The actual
prefix still pays for every rank drop. Earlier words are reused to
price pairs without imposing a prefix relation.
Based on sections 51–54 of cerny-proof-notes by @wzcxykcywl233.
The matching argument uses the short fiber bound of the parent.
-/
namespace LongReturns
namespace ChromaticFive
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*}

def Cheap (M : DFA α Q) (B : ℕ) (x y : Q) : Prop :=
  ∃ w : List α,w.length ≤ B ∧ M.evalFrom x w=M.evalFrom y w

def PairIn (M : DFA α Q) (k B : ℕ) : Prop :=
  ∀ e : Fin k → Q,Function.Injective e → ∃ i j,i≠j ∧ Cheap M B (e i) (e j)

theorem Cheap.refl (M : DFA α Q) (B : ℕ) (x : Q) : Cheap M B x x := ⟨[],by simp,rfl⟩

theorem Cheap.symm {M : DFA α Q} {B : ℕ} {x y : Q} (h : Cheap M B x y) : Cheap M B y x := by
  obtain ⟨u,ul,eq⟩ := h
  exact ⟨u,ul,eq.symm⟩

theorem drop [DecidableEq Q] (M : DFA α Q) (k B : ℕ) (hit : PairIn M k B)
    (T : Finset Q) (le : T.card ≤ k) : ∃ u : List α,u.length ≤ B ∧
      (T.image (fun x => M.evalFrom x u)).card ≤ k-1 := by
  classical
  by_cases small : T.card<k
  · exact ⟨[],by simp,by simpa using (show T.card ≤ k-1 by omega)⟩
  have sz : T.card=k := by omega
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  obtain ⟨i,j,diff,u,ul,eq⟩ := hit (fun i => (ix.symm i).val)
    (fun _ _ h => ix.symm.injective (Subtype.ext h))
  refine ⟨u,ul,?_⟩
  let a (x : Q) := M.evalFrom x u
  have less : (T.image a).card<T.card := lt_of_le_of_ne card_image_le (fun h =>
    diff (ix.symm.injective (Subtype.ext ((card_image_iff.mp h) (ix.symm i).property (ix.symm j).property eq))))
  change (T.image a).card ≤ k-1
  omega


end ChromaticFive


/- Colour the hard pairs on any four labels after every triple has an easy pair. -/
namespace FourPalette
def edge (b : Fin 6 → Bool) (i j : Fin 4) : Bool :=
  if i=j then true else
  let lo := min i.val j.val
  let hi := max i.val j.val
  b (if lo=0 then (if hi=1 then 0 else if hi=2 then 1 else 2)
     else if lo=1 then (if hi=2 then 3 else 4) else 5)
def noTri (b : Fin 6 → Bool) : Prop :=
  ∀ i j k : Fin 4,edge b i j=true ∨ edge b i k=true ∨ edge b j k=true
def covers (b : Fin 6 → Bool) (p : Fin 4 → Fin 2) : Prop :=
  ∀ i j,p i=p j → edge b i j=true

theorem paint (b : Fin 6→Bool) (h : noTri b) : ∃ p : Fin 4→Fin 2,covers b p := by
  revert b
  unfold noTri covers
  decide +kernel
end FourPalette


/- Two colors suffice on four physical labels once every triple has a cheap pair. -/
namespace FourPhysical
open ChromaticFive Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*}

private theorem everyThree (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (x y z : Q) :
    Cheap M B x y ∨ Cheap M B x z ∨ Cheap M B y z := by
  classical
  by_contra! bad
  obtain ⟨xy,xz,yz⟩ := bad
  have xy' : ¬ Cheap M B y x := fun a => xy a.symm
  have xz' : ¬ Cheap M B z x := fun a => xz a.symm
  have yz' : ¬ Cheap M B z y := fun a => yz a.symm
  have nxy : x≠y := fun e => xy (e ▸ Cheap.refl _ _ _)
  have nxz : x≠z := fun e => xz (e ▸ Cheap.refl _ _ _)
  have nyz : y≠z := fun e => yz (e ▸ Cheap.refl _ _ _)
  have nyx := nxy.symm
  have nzx := nxz.symm
  have nzy := nyz.symm
  let s : Fin 3→Q := ![x,y,z]
  have si : Function.Injective s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp_all [s]
  obtain ⟨i,j,diff,ed⟩ := h s si
  fin_cases i <;> fin_cases j <;> simp_all [s]

theorem color (M : DFA α Q) {B : ℕ} (h : PairIn M 3 B) (e : Fin 4→Q) :
    ∃ p : Fin 4→Fin 2,∀ i j,p i=p j → Cheap M B (e i) (e j) := by
  classical
  let bit (i j : Fin 4) := decide (Cheap M B (e i) (e j))
  let b : Fin 6→Bool := ![bit 0 1,bit 0 2,bit 0 3,bit 1 2,bit 1 3,bit 2 3]
  have sym (i j : Fin 4) : Cheap M B (e i) (e j) ↔ Cheap M B (e j) (e i) :=
    ⟨Cheap.symm,Cheap.symm⟩
  have eqv (i j : Fin 4) : FourPalette.edge b i j=true ↔ Cheap M B (e i) (e j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact iff_of_true (by rfl) (Cheap.refl _ _ _)
            | simpa [FourPalette.edge,b,bit] using sym _ _

  have ok : FourPalette.noTri b := by
    intro i j k
    simpa only [eqv] using everyThree M h (e i) (e j) (e k)
  obtain ⟨p,hp⟩ := FourPalette.paint b ok
  exact ⟨p,fun i j he => (eqv i j).mp (hp i j he)⟩
end FourPhysical


/- A linear physical cost after reaching four labels from a five-point entry. -/
namespace ChromaticFourTail
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]
private theorem labels (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ eq => ix.symm.injective (Subtype.ext eq),c,by simp [c]⟩

theorem step (M : DFA α Q) (hs : M.IsSynchronizing) {r k : ℕ} (hk : 2≤k)
    (e : Fin r→Q) (v : List α) (c : Q→Fin r) (ent : ∀ q,M.evalFrom q v=e (c q))
    (p : Fin r→Fin k) (B : ℕ) (easy : ∀ i j,p i=p j → Cheap M B (e i) (e j)) :
    PairIn M k (v.length+(Fintype.card Q-k+1)+B) := by
  classical
  intro s _
  have collision : ∃ u : List α,u.length≤Fintype.card Q-k+1 ∧
      ¬ Function.Injective (fun i => p (c (M.evalFrom (s i) u))) := by
    by_cases full : Function.Surjective (p ∘ c)
    · simpa using short_fiber_collision M hs (p ∘ c) full s (by simpa)
    · refine ⟨[],by simp,?_⟩
      intro inj
      apply full
      intro y
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj y
      exact ⟨s x,by simpa using hx⟩
  obtain ⟨u,ul,bad⟩ := collision
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  obtain ⟨z,zl,hit⟩ := easy _ _ eq
  exact ⟨i,j,diff,u++v++z,by simp only [List.length_append];omega,
    by simpa only [DFA.evalFrom_of_append,ent] using hit⟩

end ChromaticFourTail

namespace SixPrice
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

private theorem label (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ h => ix.symm.injective (Subtype.ext h),c,by simp [c]⟩

theorem finish (M : DFA α Q) (hs : M.IsSynchronizing) (hn : 4≤Fintype.card Q)
    (z : List α) (r4 : (univ.image (fun q => M.evalFrom q z)).card≤4)
    (B C : ℕ) (four : PairIn M 4 B) (three : PairIn M 3 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤2*z.length+B+2*C+Fintype.card Q-1 := by
  classical
  obtain ⟨f,_,g,ent4⟩ := label M z 4 hn r4
  obtain ⟨q,cq⟩ := FourPhysical.color M three f
  have two := ChromaticFourTail.step M hs (k:=2) (by decide) f z g ent4 q _ cq
  obtain ⟨u,ul,hu⟩ := drop M 4 _ four _ r4
  obtain ⟨x,xl,hx⟩ := drop M 3 _ three _ hu
  obtain ⟨y,yl,hy⟩ := drop M 2 _ two _ hx
  refine ⟨z++u++x++y,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hy),?_⟩
  simp only [List.length_append]
  omega

end SixPrice

namespace LowWord
open Finset ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem label (M : DFA α Q) (v : List α) (k : ℕ) (hk : k≤Fintype.card Q)
    (hv : (univ.image (fun q => M.evalFrom q v)).card≤k) :
    ∃ e : Fin k→Q,Function.Injective e ∧ ∃ c : Q→Fin k,∀ q,M.evalFrom q v=e (c q) := by
  classical
  let S := univ.image (fun q => M.evalFrom q v)
  obtain ⟨T,st,_,sz⟩ := exists_subsuperset_card_eq (subset_univ S) hv (by simpa using hk)
  let ix : T ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
  let c (q : Q) := ix ⟨M.evalFrom q v,st (mem_image_of_mem _ (mem_univ q))⟩
  exact ⟨fun i => (ix.symm i).val,fun _ _ h => ix.symm.injective (Subtype.ext h),c,by simp [c]⟩

end LowWord
end LongReturns

namespace LongReturns.CommonCore
open Finset ChromaticFive

section
variable {I : Type*} [DecidableEq I]

def Independent (R : I → I → Prop) (X : Finset I) : Prop :=
  ∀ x∈X,∀ y∈X,x≠y → ¬R x y

end
end LongReturns.CommonCore

namespace LongReturns.CommonCore
open Finset ChromaticFive
set_option maxHeartbeats 1200000 in
theorem breakFamily {α Q ι : Type*} [Fintype ι] [Nonempty ι] [Fintype Q] (m : ℕ) (hm : 0 < m) (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : ι → Q → ℚ) (e : Fin m → Q) (nz : ∀ x q,f x q≠0) (li : LinearIndependent ℚ f) :
    ∃ (v : List α) (a : ι),v.length ≤ Fintype.card Q-Fintype.card ι ∧ (∑ i,f a (M.evalFrom (e i) v))≠0 := by
  classical
  have hn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  let Z : (Fin m → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin m, LinearMap.proj i
  have Z_apply (g : Fin m → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : Fin m, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let orbit (v : List α) (a : ι) := fun q => f a (M.evalFrom q v)
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (a : ι), w.length ≤ k ∧ x = orbit w a}
  have gen (w : List α) (a : ι) {k} (hw : w.length ≤ k) : orbit w a ∈ V k :=
    Submodule.subset_span ⟨w, a, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, b, hl, rfl⟩
    exact ⟨w, b, hl.trans h, rfl⟩
  have dim0 : Fintype.card ι ≤ Module.finrank ℚ (V 0) := by
    have sub : Submodule.span ℚ (Set.range f) ≤ V 0 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact gen [] a le_rfl
    simpa only [finrank_span_eq_card li] using Submodule.finrank_mono sub
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp [hm.ne'] at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let x₀ := Classical.arbitrary ι
  have escape : orbit r x₀ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit,hz,hn,nz x₀ z] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r x₀ le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, b, hl, rfl⟩
        exact gen (a :: w) b (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) : orbit w x₀ ∈ V j := by
      induction w with
      | nil => exact gen [] x₀ (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card ι + j ≤ Module.finrank ℚ (V j) := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q-Fintype.card ι := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (a : ι), w.length ≤ d ∧ orbit w a ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, b, hl, rfl⟩
    exact h w b hl
  obtain ⟨w, a, hw, hbad⟩ := witness
  exact ⟨w,a,hw.trans dlen,fun h => hbad ((memH _).mpr h)⟩

set_option maxHeartbeats 1200000 in
theorem stepMany {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hs : M.IsSynchronizing) (B k r : ℕ) (hk : 2≤k) (b : List α)
    (e : Fin r → Q) (c : Q → Fin r) (entry : ∀ q,M.evalFrom q b=e (c q))
    (onto : Function.Surjective c) (S : Finset (Fin r)) (pos : S.Nonempty) (small : S.card<r)
    (shared : ∀ x∈S,∀ f : Fin k → Fin r, Function.Injective f →
      (∀ i j,i≠j → ¬Cheap M B (e (f i)) (e (f j))) → ∃ i,f i=x) :
    PairIn M k (B+b.length+(Fintype.card Q-S.card)) := by
  classical
  let _ : Nonempty S := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  let f (i : S) (q : Q) : ℚ := (if c q=i.val then (k:ℚ) else 0)-1
  have kp : (2:ℚ)≤k := by exact_mod_cast hk
  have nz (i : S) (q : Q) : f i q≠0 := by unfold f;split <;> linarith
  have li : LinearIndependent ℚ f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a h i
    obtain ⟨u,out⟩ : ∃ u,u∉S := by
      by_contra! full
      have eq : S=univ := eq_univ_of_forall full
      simp [eq] at small
    obtain ⟨q,hq⟩ := onto u
    have miss (j : S) : u≠j.val := by intro eq;exact out (eq ▸ j.property)
    have total : (∑ j,a j)=0 := by
      have eval := congrFun h q
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hq,miss] using eval
    obtain ⟨z,hz⟩ := onto i.val
    have eval := congrFun h z
    have eq : a i * (k:ℚ)=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hz,Subtype.val_inj,mul_sub,
        mul_ite,mul_zero,mul_one,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true,total,sub_zero,Pi.zero_apply] using eval
    exact (mul_eq_zero.mp eq).resolve_right (by linarith)
  intro t _
  obtain ⟨w,x,wl,bad⟩ := breakFamily k (by omega) M hs f t nz li
  rw [Fintype.card_coe] at wl
  let g (i : Fin k) := c (M.evalFrom (t i) w)
  by_contra fail
  have hard (i j : Fin k) (ne : i≠j) : ¬Cheap M B (e (g i)) (e (g j)) := by
    rintro ⟨z,zl,eq⟩
    apply fail
    refine ⟨i,j,ne,w++b++z,by simp only [List.length_append];omega,?_⟩
    simp only [DFA.evalFrom_of_append,entry]
    exact eq
  have inj : Function.Injective g := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  obtain ⟨i,hi⟩ := shared x.val x.property g inj hard
  have form (j : Fin k) : f x (M.evalFrom (t j) w) = (if j=i then (k:ℚ) else 0)-1 := by
    change (if g j=x.val then (k:ℚ) else 0)-1=_
    simp only [←hi,inj.eq_iff]
  apply bad
  simp [form,Finset.sum_sub_distrib]

end LongReturns.CommonCore

namespace LongReturns.CommonCore
open Finset ChromaticFive
variable {I : Type} [Fintype I] [DecidableEq I]

theorem localMatch (R : I → I → Prop) (sym : ∀ i j,R i j → R j i) (k : ℕ)
    (cap : ∀ X : Finset I,Independent R X → X.card≤k)
    (D : Finset I) (ind : Independent R D)
    (avoid : ∀ i∈D,∃ X : Finset I,X.card=k ∧ Independent R X ∧ i∉X) :
    ∃ f : D → I,Function.Injective f ∧ ∀ x,x.val≠f x ∧ R x.val (f x) := by
  classical
  let N (A : Finset I) := univ.filter (fun j => ∃ i∈A,i≠j ∧ R i j)
  have edge (A : Finset I) (j : I) : j∈N A ↔ ∃ i∈A,i≠j ∧ R i j := by simp [N]
  have hall (A : Finset I) (sub : A⊆D) : A.card≤(N A).card := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases empty : A=∅
      · simp [empty]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨Y,yc,yi,out⟩ := avoid i (sub hi)
      have le : A∩Y⊂A := ssubset_of_subset_of_ne inter_subset_left (by
        intro eq; exact out (mem_inter.mp (show i∈A∩Y from by rw [eq];exact hi)).2)
      have old := ih _ le (le.le.trans sub)
      have mixed : Independent R (A∪(Y\N A)) := by
        intro x hx y hy ne
        rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
        · exact ind x (sub ax) y (sub ay) ne
        · exact fun xy => (mem_sdiff.mp by').2 ((edge _ _).mpr ⟨x,ax,ne,xy⟩)
        · exact fun xy => (mem_sdiff.mp bx).2 ((edge _ _).mpr ⟨y,ay,ne.symm,sym _ _ xy⟩)
        · exact yi x (mem_sdiff.mp bx).1 y (mem_sdiff.mp by').1 ne
      have room := cap _ mixed
      have inside : N (A∩Y)⊆N A\Y := by
        intro j hj
        obtain ⟨x,hx,ne,ed⟩ := (edge _ _).mp hj
        obtain ⟨ax,yx⟩ := mem_inter.mp hx
        exact mem_sdiff.mpr ⟨(edge _ _).mpr ⟨x,ax,ne,ed⟩,fun h => yi _ yx _ h ne ed⟩
      have low := old.trans (card_le_card inside)
      have left := card_union_add_card_inter A (Y\N A)
      have right := card_le_card (show A∩(Y\N A) ⊆ A∩Y from
        fun j h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
      have b1 := card_sdiff_add_card_inter Y (N A)
      have b2 := card_sdiff_add_card_inter (N A) Y
      rw [inter_comm Y] at b1
      omega
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun x : D => fun y : I => x.val≠y ∧ R x.val y)).mp
  intro A
  let X := A.image (fun x : D => x.val)
  have sub : X⊆D := by intro i hi;obtain ⟨j,_,rfl⟩ := mem_image.mp hi;exact j.property
  have eq : X.card=A.card := card_image_of_injective _ Subtype.val_injective
  rw [←eq]
  apply (hall X sub).trans
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,ne,ed⟩ := (edge _ _).mp hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,x,hx,ne,ed⟩
end LongReturns.CommonCore

/- A matching or a strictly larger common core gives a uniform improvement,
including the case where the next rank is exactly half the available labels. -/
namespace LongReturns.LowWord
open Finset ChromaticFive CommonCore
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1600000 in
theorem matched (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r : ℕ) (lo : 2≤k) (lt : k<r) (high : r≤2*k)
    (rank : (univ.image (fun q => M.evalFrom q b)).card=r)
    (B : ℕ) (next : PairIn M (k+1) B) :
    PairIn M k (B+b.length+(Fintype.card Q-min (k-1) (2*k+1-r))) := by
  classical
  let S := univ.image (fun q => M.evalFrom q b)
  let ix : S ≃ Fin r := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];exact rank)
  let e (i : Fin r) : Q := (ix.symm i).val
  let c (q : Q) : Fin r := ix ⟨M.evalFrom q b,mem_image.mpr ⟨q,mem_univ _,rfl⟩⟩
  have entry (q : Q) : M.evalFrom q b=e (c q) := by simp [e,c]
  have ei : Function.Injective e := fun i j h => ix.symm.injective (Subtype.ext h)
  have onto : Function.Surjective c := by
    intro i
    obtain ⟨q,_,eq⟩ := mem_image.mp (ix.symm i).property
    exact ⟨q,ei ((entry q).symm.trans eq)⟩
  let R (i j : Fin r) := Cheap M B (e i) (e j)
  have cap (X : Finset (Fin r)) (ind : Independent R X) : X.card≤k := by
    by_contra! larger
    obtain ⟨Y,sub,sz⟩ := exists_subset_card_eq (show k+1≤X.card by omega)
    let iy : Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz])
    obtain ⟨i,j,ne,ed⟩ := next (fun i => e (iy.symm i).val)
      (fun _ _ eq => iy.symm.injective (Subtype.ext (ei eq)))
    exact ind _ (sub (iy.symm i).property) _ (sub (iy.symm j).property)
      (fun h => ne (iy.symm.injective (Subtype.ext h))) ed
  let C := univ.filter (fun i : Fin r => ∀ X : Finset (Fin r),X.card=k → Independent R X → i∈X)
  by_cases wide : min (k-1) (2*k+1-r) ≤ C.card
  · obtain ⟨T,sub,sz⟩ := exists_subset_card_eq wide
    rw [←sz]
    apply stepMany M hs B k r lo b e c entry onto T (card_pos.mp (by omega)) (by omega)
    intro x hx g gi hard
    have ind : Independent R (univ.image g) := by
      intro i hi j hj ne
      obtain ⟨u,_,rfl⟩ := mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact hard u v (fun eq => ne (congrArg g eq))
    obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_filter.mp (sub hx)).2 _
      (by rw [card_image_of_injective _ gi,card_univ,Fintype.card_fin]) ind)
    exact ⟨i,hi⟩
  obtain ⟨u,hu⟩ : ∃ i,i∉C := by
    by_contra! full
    have eq : C=univ := eq_univ_of_forall full
    rw [eq,card_univ,Fintype.card_fin] at wide;omega
  have witness (i : Fin r) (hi : i∉C) : ∃ X : Finset (Fin r), X.card=k ∧ Independent R X ∧ i∉X := by
    by_contra! no
    exact hi (mem_filter.mpr ⟨mem_univ _,no⟩)
  obtain ⟨A,ac,ai,_⟩ := witness u hu
  let D := A\C
  have sub : C⊆A := fun i hi => (mem_filter.mp hi).2 _ ac ai
  have dc : D.card=k-C.card := by rw [show D=A\C from rfl,card_sdiff_of_subset sub,ac]
  have side : D⊆A := sdiff_subset
  obtain ⟨f,fi,hf⟩ := localMatch R (fun _ _ h => Cheap.symm h) k cap D
    (fun x hx y hy ne => ai x (side hx) y (side hy) ne)
    (fun x hx => witness x (mem_sdiff.mp hx).2)
  have dis : Disjoint A (univ.image f) := by
    apply disjoint_left.mpr
    intro j ja jf
    obtain ⟨x,_,rfl⟩ := mem_image.mp jf
    exact ai _ (side x.property) _ ja (hf x).1 (hf x).2
  have cover : A∪univ.image f=univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_univ,card_univ,Fintype.card_fin,
      Fintype.card_coe,ac,dc]
    omega
  have owner (i : Fin r) : ∃ x : A,i=x.val ∨ ∃ d : D,d.val=x.val ∧ f d=i := by
    rcases mem_union.mp (show i∈A∪univ.image f from cover ▸ mem_univ _) with h|h
    · exact ⟨⟨i,h⟩,.inl rfl⟩
    obtain ⟨d,_,eq⟩ := mem_image.mp h
    exact ⟨⟨d.val,side d.property⟩,.inr ⟨d,rfl,eq⟩⟩
  choose g own using owner
  let iy : A ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,ac])
  have ok (i j : Fin r) (eq : iy (g i)=iy (g j)) : R i j := by
    have val := congrArg Subtype.val (iy.injective eq)
    rcases own i with h|⟨x,h,fx⟩ <;> rcases own j with t|⟨y,t,fy⟩
    · rw [show i=j from h.trans (val.trans t.symm)];exact Cheap.refl _ _ _
    · rw [show i=y.val from h.trans (val.trans t.symm),←fy];exact (hf y).2
    · rw [show j=x.val from t.trans (val.symm.trans h.symm),←fx];exact Cheap.symm (hf x).2
    · have same : x=y := Subtype.ext (h.trans (val.trans t.symm))
      rw [←fx,←fy,same];exact Cheap.refl _ _ _
  have hit := ChromaticFourTail.step M hs lo e b c entry (fun i => iy (g i)) B ok
  intro t ti
  obtain ⟨i,j,ne,w,wl,eff⟩ := hit t ti
  have size : r≤Fintype.card Q := by rw [←rank];exact card_le_univ _
  exact ⟨i,j,ne,w,by omega,eff⟩
end LongReturns.LowWord

namespace LongReturns.LowWord.Reuse
open Finset ChromaticFive

variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
private theorem relax {M : DFA α Q} {k B C : ℕ} (p : PairIn M k B) (le : B ≤ C) :
    PairIn M k C := by
  intro e he
  obtain ⟨i, j, ne, w, wl, h⟩ := p e he
  exact ⟨i, j, ne, w, wl.trans le, h⟩

/-- A word of rank at most k gives an initial price on every k-set. -/
theorem start (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    PairIn M k (b.length + (Fintype.card Q - (k - 1))) := by
  obtain ⟨e, _, c, entry⟩ := label M b k hi rank
  have p := ChromaticFourTail.step M hs lo e b c entry id 0
    (fun i j h => by change i = j at h; subst j; exact Cheap.refl _ _ _)
  exact relax p (by omega)

/-- The word used to pay this step may be any earlier word with a
sufficiently small image. Its actual rank may be below the cap. -/
theorem reuse (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α)
    (k r s : ℕ) (lo : 2 ≤ k) (size : k ≤ Fintype.card Q)
    (upper : r ≤ 2*k) (save₁ : s ≤ k-1) (save₂ : r+s ≤ 2*k+1)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ r)
    (B : ℕ) (next : PairIn M (k+1) B) :
    PairIn M k (B + b.length + (Fintype.card Q - s)) := by
  let m := (univ.image (fun q => M.evalFrom q b)).card
  change m ≤ r at rank
  by_cases small : m ≤ k
  · exact relax (start M hs b k lo size small) (by omega)
  have p := matched M hs b k m lo (by omega) (by omega) rfl B next
  exact relax p (by omega)

/-- Extend the actual prefix. If a step has already been skipped by a
larger rank drop, the empty suffix is allowed. -/
private theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length + B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u, ul, hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b ++ u, by rw [List.length_append]; omega, ?_⟩
  simpa [image_image, Function.comp_def, DFA.evalFrom_of_append] using hu

end LongReturns.LowWord.Reuse

namespace LongReturns.OrbitWindow
open Finset
variable {α Q I : Type}
def Turn (M : DFA α Q) (e : I→Q) (j B : ℕ) : Prop :=
  ∀ X : Finset I,X.card=j → ∃ (w : List α) (f : I→I),w.length≤B ∧
    (∀ i,M.evalFrom (e i) w=e (f i)) ∧ ∃ i∈X,∃ l∈X,i≠l ∧ f i=f l

end LongReturns.OrbitWindow

/- A non-bipartite graph contains an injectively labelled odd closed walk.
The only application is to finite sets of labels, with edges representing pairs
that cannot yet be merged at a given price. -/
namespace LongReturns.OddCycle
open Finset
variable {I : Type} {R : I→I→Prop} {n m : ℕ} {x y z : I}

def Walk (R : I→I→Prop) (n : ℕ) (x y : I) : Prop :=
  ∃ f : ℕ→I,f 0=x ∧ f n=y ∧ ∀ i,i<n → R (f i) (f (i+1))

theorem Walk.nil (x : I) : Walk R 0 x x := ⟨fun _ => x,rfl,rfl,by simp⟩

theorem Walk.one (h : R x y) : Walk R 1 x y := by
  refine ⟨fun i => if i=0 then x else y,by simp,by simp,?_⟩
  intro i hi
  simpa [show i=0 by omega] using h

theorem Walk.rev (sym : ∀ i j,R i j → R j i) (p : Walk R n x y) : Walk R n y x := by
  obtain ⟨f,h₁,h₂,h⟩:=p
  refine ⟨fun i => f (n-i),by simpa,by simpa,?_⟩
  intro i hi
  apply sym
  have adj:=h (n-(i+1)) (by omega)
  rwa [show n-(i+1)+1=n-i by omega] at adj

theorem Walk.cat (p : Walk R n x y) (q : Walk R m y z) : Walk R (n+m) x z := by
  obtain ⟨f,fx,fy,fe⟩:=p
  obtain ⟨g,gy,gz,ge⟩:=q
  let t (i : ℕ) := if i≤n then f i else g (i-n)
  have a (i : ℕ) (h : i≤n) : t i=f i := if_pos h
  have b (i : ℕ) (h : n≤ i) : t i=g (i-n) := by
    by_cases eq : i=n
    · subst i;rw [a n le_rfl,Nat.sub_self,fy,gy]
    exact if_neg (by omega)
  refine ⟨t,(a _ (by omega)).trans fx,by rw [b _ (by omega),Nat.add_sub_cancel_left,gz],?_⟩
  intro i hi
  by_cases small : i<n
  · rw [a _ (by omega),a _ (by omega)]
    exact fe _ small
  · rw [b _ (by omega),b _ (by omega),show i+1-n=i-n+1 by omega]
    exact ge _ (by omega)

def ClosedOdd (R : I→I→Prop) (n : ℕ) := n%2=1 ∧ ∃ i,Walk R n i i

theorem color (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (no : ∀ n, ¬ ClosedOdd R n) :
    ∃ col : I→Fin 2,∀ i j,R i j → col i≠col j := by
  classical
  let S : Setoid I := {
    r := fun i j => ∃ n,Walk R n i j
    iseqv := ⟨fun i => ⟨0,.nil i⟩,
      fun h => by obtain ⟨n,p⟩:=h;exact ⟨n,p.rev sym⟩,
      fun p q => by obtain ⟨n,p⟩:=p;obtain ⟨m,q⟩:=q;exact ⟨_,p.cat q⟩⟩ }
  let base (i : I) := (Quotient.mk S i).out
  have ex (i : I) : ∃ n,Walk R n (base i) i := Quotient.exact (Quotient.out_eq (Quotient.mk S i))
  choose d path using ex
  refine ⟨fun i => ⟨d i%2,by omega⟩,?_⟩
  intro i j adj eq
  have same : base i=base j := congrArg Quotient.out (Quotient.sound (s:=S) (a:=i) (b:=j)
    (show ∃ n,Walk R n i j from ⟨1,.one adj⟩))
  have back:= (path j).rev sym
  rw [←same] at back
  apply no (d i+1+d j)
  have h : d i%2=d j%2 := congrArg Fin.val eq
  exact ⟨by omega,base i,((path i).cat (.one adj)).cat back⟩

theorem simple (R : I→I→Prop) (n : ℕ) (hn : ClosedOdd R n) (short : ∀ m,m<n → ¬ClosedOdd R m) :
    ∃ f : ℕ→I,f n=f 0 ∧ (∀ i,i<n → R (f i) (f (i+1))) ∧
      Function.Injective (fun i : Fin n => f i.val) := by
  obtain ⟨odd,x,f,ha,hb,h⟩:=hn
  have part (i j : ℕ) (ij : i≤j) (jn : j≤n) : Walk R (j-i) (f i) (f j) := by
    refine ⟨fun b => f (i+b),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
    intro b bh
    exact h _ (by omega)
  have ne (i j : ℕ) (ij : i<j) (jn : j<n) (eq : f i=f j) : False := by
    have mid := part i j ij.le jn.le
    rw [eq] at mid
    by_cases even : (j-i)%2=1
    · exact short _ (by show j-i<n;omega) ⟨even,_,mid⟩
    have left := part 0 i (by omega) (by omega)
    have right := part j n jn.le le_rfl
    rw [eq,ha] at left
    rw [hb] at right
    exact short (i-0+(n-j)) (by omega) ⟨by omega,x,left.cat right⟩
  refine ⟨f,hb.trans ha.symm,h,?_⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with ij|eq'|ji
  · exact (ne _ _ ij j.isLt eq).elim
  · exact Fin.ext eq'
  · exact (ne _ _ ji i.isLt eq.symm).elim

/-- Every graph on a set of at most k+2 vertices is two-colourable if every
induced subgraph of size at most k+1 is, provided k is even. -/
theorem extend (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (X : Finset I) (k : ℕ) (ev : k%2=0) (size : X.card≤k+2)
    (proper : ∀ Y : Finset I,Y⊆X → Y.card≤k+1 →
      ∃ col : I→Fin 2,∀ i∈Y,∀ j∈Y,R i j → col i≠col j) :
    ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
  classical
  let E (i j : X) := R i.val j.val
  have no : ¬ ∃ n,ClosedOdd E n := by
    intro ex
    let n := Nat.find ex
    have hn : ClosedOdd E n:=Nat.find_spec ex
    obtain ⟨f,endp,adj,inj⟩:=simple E n hn (fun _ h => Nat.find_min ex h)
    have count : n≤X.card := by simpa using Fintype.card_le_of_injective _ inj
    let Y:= (range n).image (fun i => (f i).val)
    have sub : Y⊆X := by
      intro y hy
      obtain ⟨i,_,rfl⟩:=mem_image.mp hy
      exact (f i).property
    have yc : Y.card≤k+1 := by
      have h:=hn.1
      exact card_image_le.trans (by rw [card_range];omega)
    obtain ⟨col,ok⟩:=proper Y sub yc
    have mem (i) (h : i≤n) : (f i).val∈Y := by
      by_cases hi : i=n
      · rw [hi,endp]
        exact mem_image_of_mem _ (mem_range.mpr (show 0<n by have:=hn.1;omega))
      exact mem_image_of_mem _ (mem_range.mpr (show i<n by omega))
    let c (i) := (col (f i).val).val
    have parity (i) (h : i≤n) : (i+c i)%2=c 0 := by
      induction i with
      | zero => have : c 0<2 := (col (f 0).val).isLt;omega
      | succ i ih =>
        have prev:=ih (by omega)
        have diff : c i≠c (i+1) := fun eq => ok _ (mem i (by omega)) _ (mem (i+1) h)
          (adj i h) (Fin.ext eq)
        have a : c i<2:=(col (f i).val).isLt
        have b : c (i+1)<2:=(col (f (i+1)).val).isLt
        omega
    have same : c n=c 0 := by simp [c,endp]
    have odd:=hn.1
    have := parity n le_rfl
    omega
  obtain ⟨col,ok⟩:=color E (fun i j => sym i.val j.val) (fun n h => no ⟨n,h⟩)
  refine ⟨fun i => if hi : i∈X then col ⟨i,hi⟩ else 0,?_⟩
  intro i hi j hj h
  simp only [dif_pos hi,dif_pos hj]
  exact ok ⟨i,hi⟩ ⟨j,hj⟩ h
end LongReturns.OddCycle

/- Pay for only odd-size collisions at the final pair. A projection onto
at most 2m points costs its length, at most n-1 moves to break a colouring,
and one price for each odd size from three to 2m-1. -/
namespace LongReturns.OddCycle
open Finset ChromaticFive OrbitWindow
variable {α Q I J : Type}

def Paint (M : DFA α Q) (e : I→Q) (k B : ℕ) :=
  ∀ X : Finset I,X.card≤k → ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,col i=col j → Cheap M B (e i) (e j)

theorem base (M : DFA α Q) (e : I→Q) : Paint M e 2 0 := by
  classical
  intro X h
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le (α:=X) (β:=Fin 2) (by simpa)
  refine ⟨fun i => if hi : i∈X then f ⟨i,hi⟩ else 0,?_⟩
  intro i hi j hj eq
  simp only [dif_pos hi,dif_pos hj] at eq
  have same : i=j := congrArg Subtype.val (f.injective eq)
  rw [same];exact Cheap.refl _ _ _

theorem upgrade [DecidableEq J] (M : DFA α Q) (e : I→Q) (g : J→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M g k B)
    (compress : ∀ Y : Finset I,Y.card≤k+1 →
      ∃ (w : List α) (f : I→J),w.length≤C ∧ (Y.image f).card≤k ∧
        ∀ i∈Y,M.evalFrom (e i) w=g (f i)) :
    Paint M e (k+2) (B+C) := by
  classical
  intro X xc
  let R (i j : I) := ¬Cheap M (B+C) (e i) (e j)
  have sym (i j) (h : R i j) : R j i := fun h' => h h'.symm
  have colors : ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j := by
    apply extend R sym X k ev xc
    intro Y _ yc
    obtain ⟨w,f,wl,small,act⟩:=compress Y yc
    obtain ⟨col,ok⟩:=prev _ small
    refine ⟨col ∘ f,?_⟩
    intro i hi j hj hard eq
    obtain ⟨t,tl,ht⟩:=ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj) eq
    exact hard ⟨w++t,by rw [List.length_append];omega,
      by rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append,act i hi,act j hj,ht]⟩
  obtain ⟨col,ok⟩:=colors
  exact ⟨col,fun i hi j hj eq => by by_contra no;exact ok i hi j hj no eq⟩

theorem globalStep [DecidableEq Q] (M : DFA α Q) (k B C : ℕ) (ev : k%2=0)
    (prev : Paint M id k B) (price : PairIn M (k+1) C) :
    Paint M id (k+2) (B+C) := by
  apply upgrade M id id k B C ev prev
  intro Y yc
  obtain ⟨w,wl,ws⟩:=ChromaticFive.drop M _ _ price Y yc
  exact ⟨w,fun i => M.evalFrom i w,wl,ws,fun _ _ => rfl⟩

theorem pull [DecidableEq Q] (M : DFA α Q) (e : I→Q) (k B : ℕ)
    (h : Paint M id k B) : Paint M e k B := by
  intro X xc
  obtain ⟨col,ok⟩:=h (X.image e) (card_image_le.trans xc)
  exact ⟨col ∘ e,fun i hi j hj => ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)⟩

theorem turnStep [DecidableEq I] (M : DFA α Q) (e : I→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M e k B) (p : Turn M e (k+1) C) :
    Paint M e (k+2) (B+C) := by
  apply upgrade M e e k B C ev prev
  intro Y yc
  by_cases small : Y.card≤k
  · exact ⟨[],id,by simp,by simpa,fun _ _ => rfl⟩
  obtain ⟨w,f,wl,act,i,hi,j,hj,ne,eq⟩:=p Y (by omega)
  have red : (Y.image f).card<Y.card := by
    by_contra! no
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le no) hi hj eq)
  exact ⟨w,f,wl,by omega,fun i _ => act i⟩

theorem localStep [DecidableEq Q] (M : DFA α Q) (e : I→Q)
    (k B C : ℕ) (ev : k%2=0) (prev : Paint M id k B)
    (p : ∀ Y : Finset I,Y.card=k+1 → ∃ i∈Y,∃ j∈Y,i≠j ∧ Cheap M C (e i) (e j)) :
    Paint M e (k+2) (B+C) := by
  apply upgrade M e id k B C ev prev
  intro Y yc
  by_cases small : Y.card≤k
  · exact ⟨[],e,by simp,card_image_le.trans small,fun _ _ => rfl⟩
  obtain ⟨i,hi,j,hj,ne,w,wl,eq⟩:=p Y (by omega)
  let f (i : I) := M.evalFrom (e i) w
  have red : (Y.image f).card<Y.card := by
    by_contra! no
    exact ne (injOn_of_card_image_eq (le_antisymm card_image_le no) hi hj eq)
  exact ⟨w,f,wl,by omega,fun _ _ => rfl⟩

variable [Fintype Q] [DecidableEq Q]

theorem pay (M : DFA α Q) (hs : M.IsSynchronizing) {r : ℕ}
    (e : Fin r→Q) (c : Q→Fin r) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B : ℕ) (p : Paint M e r B) : PairIn M 2 (B+u.length+Fintype.card Q-1) := by
  by_cases size : 2≤Fintype.card Q
  · obtain ⟨col,ok⟩:=p univ (by simp)
    have two:=ChromaticFourTail.step M hs (k:=2) (by decide) e u c entry col B
      (fun i j => ok i (mem_univ i) j (mem_univ j))
    convert two using 1
    omega
  intro f fi
  have h:=Fintype.card_le_of_injective _ fi
  rw [Fintype.card_fin] at h
  omega

omit [Fintype Q] in
theorem fourPaint (M : DFA α Q) (B : ℕ) (t : PairIn M 3 B) :
    Paint M id 4 B := by
  simpa only [Nat.zero_add] using globalStep M 2 0 B (by decide) (base M id) t

omit [Fintype Q] in
theorem sixPaint (M : DFA α Q) (B C : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) :
    Paint M id 6 (B+C) :=
  globalStep M 4 B C (by decide) (fourPaint M B t) p

omit [Fintype Q] in
theorem eightPaint (M : DFA α Q) (B C D : ℕ)
    (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) :
    Paint M id 8 (B+C+D) :=
  globalStep M 6 _ D (by decide) (sixPaint M B C t p) s

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤6)
    (B C : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) :
    PairIn M 2 (B+C+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 6 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (sixPaint M B C t p))

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤8)
    (B C D : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 8 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (eightPaint M B C D t p s))

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (u : List α) (rank : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (B C D E : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C) (s : PairIn M 7 D) (r : PairIn M 9 E) :
    PairIn M 2 (B+C+D+E+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u 10 ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (globalStep M 8 _ E (by decide) (eightPaint M B C D t p s) r))

theorem eightLocal (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 8→Q) (c : Q→Fin 8) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B C D : ℕ) (t : PairIn M 3 B) (p : PairIn M 5 C)
    (loc : ∀ X : Finset (Fin 8),X.card=7 → ∃ i∈X,∃ j∈X,i≠j ∧ Cheap M D (e i) (e j)) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _ (localStep M e 6 _ D (by decide) (sixPaint M B C t p) loc)

theorem eightTurns (M : DFA α Q) (hs : M.IsSynchronizing)
    (e : Fin 8→Q) (c : Q→Fin 8) (u : List α) (entry : ∀ q,M.evalFrom q u=e (c q))
    (B C D : ℕ) (t : PairIn M 3 B) (p : Turn M e 5 C) (s : Turn M e 7 D) :
    PairIn M 2 (B+C+D+u.length+Fintype.card Q-1) :=
  pay M hs e c u entry _
    (turnStep M e 6 _ D (by decide) (turnStep M e 4 _ C (by decide) (pull M e 4 B (fourPaint M B t)) p) s)

end LongReturns.OddCycle

/- Odd-cycle prices for one low-rank word, or two independent words.
Compared with repeatedly billing a four-point prefix, this saves the
prices of all even-cardinality drops from six onward. -/
namespace LongReturns.OddPrices
open Finset ChromaticFive LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxRecDepth 4096 in
theorem sixTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b u5 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6)
    (r5 : (univ.image (fun q => M.evalFrom q u5)).card≤5) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+32≤6*b.length+6*u5.length+11*Fintype.card Q := by
  have p5:=start M hs u5 5 (by decide) (by omega) r5
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 6 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs b 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.six M hs (by omega) b rank _ _ p3 p5
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤18*b.length+17*Fintype.card Q-62 := by
  have p:=start M hs b 6 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 6 _ p b rank
  obtain ⟨w,hw,wl⟩:=sixTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem sevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+59≤8*b.length+10*u6.length+17*Fintype.card Q := by
  have p6:=start M hs u6 6 (by decide) (by omega) r6
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 7 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 7 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.six M hs (by omega) u6 r6 _ _ p3 p5
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤28*b.length+27*Fintype.card Q-119 := by
  have p:=start M hs b 7 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 7 _ p b rank
  obtain ⟨w,hw,wl⟩:=sevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem eightTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+111≤15*b.length+13*u7.length+27*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 8 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 8 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) b rank _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤41*b.length+40*Fintype.card Q-202 := by
  have p:=start M hs b 8 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem nineTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+191≤21*b.length+20*u8.length+40*Fintype.card Q := by
  have p8:=start M hs u8 8 (by decide) (by omega) r8
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 9 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 9 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 9 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.eight M hs (by omega) u8 r8 _ _ _ p3 p5 p7
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤61*b.length+60*Fintype.card Q-351 := by
  have p:=start M hs b 9 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 9 _ p b rank
  obtain ⟨w,hw,wl⟩:=nineTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem tenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+330≤35*b.length+26*u9.length+60*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) b rank _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤87*b.length+86*Fintype.card Q-564 := by
  have p:=start M hs b 10 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+535≤49*b.length+38*u10.length+86*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advanceOdd M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advanceOdd M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advanceOdd M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advanceOdd M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advanceOdd M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have p2:=OddCycle.ten M hs (by omega) u10 r10 _ _ _ _ p3 p5 p7 p9
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eleven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤125*b.length+124*Fintype.card Q-915 := by
  have p:=start M hs b 11 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 11 _ p b rank
  obtain ⟨w,hw,wl⟩:=elevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.OddPrices

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α Q inst dec M hs b L
  dsimp only
  intro pay
  rcases pay with ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩
  · obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.six M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.seven M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.eight M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.nine M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.ten M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.eleven M hs ge b r
    exact ⟨w,hw,by omega⟩
