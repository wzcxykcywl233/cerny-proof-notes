import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Odd matchings and compression with two independent words

A shortest odd obstruction to two-colouring has odd cardinality. Each
even step in the colouring argument is therefore free. The actual
prefix still pays for every rank drop. Earlier words are reused to
price pairs without imposing a prefix relation.
Based on sections 51–57 of cerny-proof-notes by @wzcxykcywl233.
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


end LongReturns.OddPrices


namespace LongReturns.SplitWindow
open ChromaticFive
variable {α Q : Type}
theorem relax {M : DFA α Q} {k B C : ℕ} (p : PairIn M k B) (bc : B≤C) : PairIn M k C := by
  intro t ti
  obtain ⟨i,j,ne,w,wl,we⟩ := p t ti
  exact ⟨i,j,ne,w,wl.trans bc,we⟩

theorem inc {M : DFA α Q} {B C : ℕ} {x y : Q} (p : Cheap M B x y) (bc : B≤C) : Cheap M C x y := by
  obtain ⟨w,wl,we⟩ := p
  exact ⟨w,wl.trans bc,we⟩

end LongReturns.SplitWindow

/- At rank 2h+2 the last pair can be paid for with the odd terms alone.
The reset bound includes each physical drop exactly once before the last pair. -/
namespace LongReturns.OddCycle
open Finset ChromaticFive OrbitWindow
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q I : Type} [Fintype Q] [DecidableEq Q]

def oddFee (B : ℕ→ℕ) (h : ℕ) := ∑ i ∈ range h,B (2*i+3)
def allFee (B : ℕ→ℕ) (h : ℕ) := ∑ i ∈ range h,B (i+3)

omit [Fintype Q] in
theorem paintOdd (M : DFA α Q) (B : ℕ→ℕ) (h : ℕ)
    (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    Paint M id (2*h+2) (oddFee B h) := by
  induction h with
  | zero => simpa [oddFee] using base M id
  | succ h ih =>
    have p:=globalStep M (2*h+2) _ _ (by omega) (ih (fun i h' => price i (by omega))) (price h (by omega))
    rwa [oddFee,sum_range_succ,show 2*(h+1)+2=2*h+2+2 by omega]

omit [Fintype Q] [DecidableEq Q] in
theorem paintLocal [DecidableEq I] (M : DFA α Q) (e : I→Q) (B : ℕ→ℕ) (h : ℕ)
    (price : ∀ i,i<h → Turn M e (2*i+3) (B (2*i+3))) :
    Paint M e (2*h+2) (oddFee B h) := by
  induction h with
  | zero => simpa [oddFee] using base M e
  | succ h ih =>
    have p:=turnStep M e (2*h+2) _ _ (by omega) (ih (fun i h' => price i (by omega))) (price h (by omega))
    rwa [oddFee,sum_range_succ,show 2*(h+1)+2=2*h+2+2 by omega]

theorem finalPair (M : DFA α Q) (hs : M.IsSynchronizing) (B : ℕ→ℕ)
    (h : ℕ) (ge : 2*h+2≤Fintype.card Q) (u : List α)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (price : ∀ i,i<h → PairIn M (2*i+3) (B (2*i+3))) :
    PairIn M 2 (oddFee B h+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u _ ge rank
  exact pay M hs e c u entry _ (pull M e _ _ (paintOdd M B h price))

omit [Fintype Q] in
theorem reduce (M : DFA α Q) (B : ℕ→ℕ) (j : ℕ)
    (price : ∀ i,3≤ i → i≤j+2 → PairIn M i (B i))
    (T : Finset Q) (sz : T.card≤j+2) :
    ∃ v : List α,v.length≤allFee B j ∧
      (T.image (fun q => M.evalFrom q v)).card≤2 := by
  induction j generalizing T with
  | zero => exact ⟨[],by simp [allFee],by simpa using sz⟩
  | succ j ih =>
    obtain ⟨w,wl,wh⟩:=ChromaticFive.drop M (j+3) _ (price _ (by omega) (by omega)) T sz
    obtain ⟨t,tl,th⟩:=ih (fun i il iu => price i il (by omega)) _ wh
    refine ⟨w++t,?_,?_⟩
    · unfold allFee at tl ⊢
      rw [sum_range_succ,List.length_append]
      omega
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using th

theorem reset (M : DFA α Q) (hs : M.IsSynchronizing) (B : ℕ→ℕ)
    (h : ℕ) (ge : 2*h+2≤Fintype.card Q) (u : List α)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (price : ∀ i,3≤ i → i≤2*h+2 → PairIn M i (B i)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤2*u.length+allFee B (2*h)+oddFee B h+Fintype.card Q-1 := by
  have last:=finalPair M hs B h ge u rank (fun i il => price _ (by omega) (by omega))
  obtain ⟨v,vl,hv⟩:=reduce M B (2*h) price _ rank
  obtain ⟨t,tl,ht⟩:=ChromaticFive.drop M 2 _ last _ hv
  refine ⟨u++v++t,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht),?_⟩
  simp only [List.length_append]
  omega

theorem savings (B : ℕ→ℕ) (h : ℕ) :
    allFee B (2*h) = oddFee B h + ∑ i ∈ range h,B (2*i+4) := by
  unfold allFee oddFee
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    rw [show 2*h+1+3=2*h+4 by omega];omega

end LongReturns.OddCycle

/- Rigidity at any odd cardinality. At the lower budget all proper
subgraphs are bipartite. If the higher budget still fails, both graphs
are the same chordless spanning odd cycle. -/
namespace LongReturns.TightOdd
open Finset OddCycle
variable {I : Type} {r : ℕ}

def Adj (i j : Fin r) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨ (i.val=0 ∧ j.val+1=r) ∨ (j.val=0 ∧ i.val+1=r)

theorem noShort (R : I→I→Prop)
    (small : ∀ X : Finset I,X.card<r →
      ∃ col : I→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j)
    (m : ℕ) (lt : m<r) : ¬ClosedOdd R m := by
  classical
  rintro ⟨odd,x,f,ha,hb,h⟩
  let Y := (range m).image f
  have yc : Y.card<r := lt_of_le_of_lt card_image_le (by rwa [card_range])
  obtain ⟨col,ok⟩:=small Y yc
  have mem (i) (p : i≤ m) : f i∈Y := by
    by_cases hi : i=m
    · rw [hi,hb,←ha]
      exact mem_image_of_mem _ (mem_range.mpr (show 0< m by omega))
    exact mem_image_of_mem _ (mem_range.mpr (show i< m by omega))
  let c (i) := (col (f i)).val
  have parity (i) (p : i≤ m) : (i+c i)%2=c 0 := by
    induction i with
    | zero => have : c 0<2 := (col (f 0)).isLt; omega
    | succ i ih =>
      have prev:=ih (by omega)
      have diff : c i≠c (i+1) := fun eq => ok _ (mem i (by omega)) _ (mem (i+1) p)
        (h i p) (Fin.ext eq)
      have a : c i<2:=(col (f i)).isLt
      have b : c (i+1)<2:=(col (f (i+1))).isLt
      omega
  have same : c m=c 0 := by simp [c,ha,hb]
  have := parity m le_rfl
  omega

theorem rigid (R S : Fin r→Fin r→Prop)
    (sym : ∀ i j,R i j → R j i) (symS : ∀ i j,S i j → S j i)
    (sub : ∀ i j,S i j → R i j)
    (small : ∀ X : Finset (Fin r),X.card<r →
      ∃ col : Fin r→Fin 2,∀ i∈X,∀ j∈X,R i j → col i≠col j)
    (fail : ¬∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j) :
    ∃ f : Fin r ≃ Fin r,(∀ i j,Adj i j → S (f i) (f j)) ∧
      ∀ i j,R (f i) (f j) → Adj i j := by
  classical
  have ex : ∃ n,ClosedOdd S n := by
    by_contra none
    exact fail (color S symS (fun n h => none ⟨n,h⟩))
  have same : Nat.find ex=r := by
    obtain ⟨_,_,_,inj⟩:=simple S (Nat.find ex) (Nat.find_spec ex) (fun _ h => Nat.find_min ex h)
    have upper : Nat.find ex ≤ r := by simpa using Fintype.card_le_of_injective _ inj
    apply le_antisymm upper
    by_contra! lt
    apply noShort S (r:=r) _ _ lt (Nat.find_spec ex)
    intro X hX
    obtain ⟨col,ok⟩:=small X hX
    exact ⟨col,fun i hi j hj e => ok i hi j hj (sub _ _ e)⟩
  have odd : ClosedOdd S r:= by have p:=Nat.find_spec ex; rw [same] at p; exact p
  obtain ⟨v,close,edge,inj⟩:=simple S r odd (fun m h => Nat.find_min ex (by omega))
  let f : Fin r ≃ Fin r := Equiv.ofBijective (fun i => v i.val)
    ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨f,?_,?_⟩
  · intro i j h
    change S (v i.val) (v j.val)
    rcases h with h|h|⟨a,b⟩|⟨a,b⟩
    · rw [←h];exact edge _ i.isLt
    · rw [←h];exact symS _ _ (edge _ j.isLt)
    · have p:=edge _ j.isLt;rw [b,close] at p;rw [a];exact symS _ _ p
    · have p:=edge _ i.isLt;rw [b,close] at p;rw [a];exact p
  have walk (i j : ℕ) (ij : i≤j) (jr : j≤r) : Walk R (j-i) (v i) (v j) := by
    refine ⟨fun x => v (i+x),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
    intro x hx
    exact sub _ _ (edge _ (by omega))
  have ordered (i j : Fin r) (ij : i.val≤j.val) (h : R (f i) (f j)) : Adj i j := by
    change R (v i.val) (v j.val) at h
    by_contra contra
    unfold Adj at contra
    have rodd:=odd.1
    by_cases even : (j.val-i.val)%2=0
    · exact noShort R small (j.val-i.val+1) (by omega)
        ⟨by omega,_,(walk _ _ ij j.isLt.le).cat (.one (sym _ _ h))⟩
    have back:=walk j.val r j.isLt.le le_rfl
    rw [close] at back
    exact noShort R small (i.val-0+1+(r-j.val)) (by omega)
      ⟨by omega,_,((walk 0 _ (Nat.zero_le _) i.isLt.le).cat (.one h)).cat back⟩
  intro i j h
  rcases le_total i.val j.val with w|w
  · exact ordered i j w h
  have p:=ordered j i w (sym _ _ h)
  unfold Adj at *
  omega

end LongReturns.TightOdd
/- At most two deletions can leave non-bipartite graphs on a set
with all subgraphs on two fewer vertices bipartite. Three such deletions
would give nonadjacent twins in a vertex-critical graph. -/
namespace LongReturns.TightOdd
open Finset
variable {I : Type} [DecidableEq I]

def Bicolour (R : I→I→Prop) (U : Finset I) :=
  ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,R i j → col i≠col j

open scoped Classical in
noncomputable def hood (R : I→I→Prop) (U : Finset I) (i : I) := U.filter (R i)

theorem degreeTwo (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (r : ℕ) (lo : 5≤r) (uc : U.card=r)
    (small : ∀ V : Finset I,V⊆U → V.card<r → Bicolour R V)
    (fail : ¬Bicolour R U) (x : I) (hx : x∈U) :
    (hood R U x).card=2 := by
  classical
  let g : Fin r ≃ U := (Fintype.equivFinOfCardEq (α:=U) (by simpa using uc)).symm
  let S (i j : Fin r) := R (g i).val (g j).val
  have ss (i j) (h : S i j) : S j i:=sym _ _ h
  have tiny (X : Finset (Fin r)) (n : X.card<r) : Bicolour S X := by
    let Y:=X.image (fun i => (g i).val)
    have sub : Y⊆U:=image_subset_iff.mpr (fun i _ => (g i).property)
    obtain ⟨col,ok⟩:=small Y sub (lt_of_le_of_lt card_image_le n)
    exact ⟨fun i => col (g i).val,fun i hi j hj => ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)⟩
  have full : ¬∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j := by
    rintro ⟨col,ok⟩
    apply fail
    refine ⟨fun y => if h : y∈U then col (g.symm ⟨y,h⟩) else 0,?_⟩
    intro i hi j hj edge
    simp only [dif_pos hi,dif_pos hj]
    apply ok
    simpa [S] using edge
  obtain ⟨f,step,back⟩:=rigid S S ss ss (fun _ _ => id) tiny full
  let a:=f.trans g
  obtain ⟨i,h⟩:=a.surjective ⟨x,hx⟩
  have xi : (a i).val=x := congrArg Subtype.val h
  have edges (j : Fin r) : R x (a j).val ↔ Adj i j := by
    rw [←xi]
    exact ⟨back i j,step i j⟩
  let p : Fin r:=⟨if i.val=0 then r-1 else i.val-1,by split <;> omega⟩
  let q : Fin r:=⟨if i.val+1=r then 0 else i.val+1,by split <;> omega⟩
  have neq : (a p).val≠(a q).val := by
    intro eq
    have he : p.val=q.val:=congrArg Fin.val (a.injective (Subtype.ext eq))
    simp only [p,q] at he
    split_ifs at he <;> omega
  have which (j : Fin r) : Adj i j ↔ j=p ∨ j=q := by
    simp only [Adj,Fin.ext_iff,p,q]
    split_ifs <;> omega
  have pair : hood R U x={(a p).val,(a q).val} := by
    ext z
    by_cases hz : z∈U
    · obtain ⟨j,hj⟩:=a.surjective ⟨z,hz⟩
      have zj : (a j).val=z := congrArg Subtype.val hj
      have test (b : Fin r) : z=(a b).val ↔ j=b :=
        ⟨fun eq => a.injective (Subtype.ext (zj.trans eq)),fun eq => by rw [←eq,zj]⟩
      have check : R x z ↔ j=p ∨ j=q:=by rw [←zj,edges,which]
      simp only [hood,mem_filter,hz,true_and,mem_insert,mem_singleton,test,check]
    · have out (j : Fin r) : z≠(a j).val := fun eq => hz (eq ▸ (a j).property)
      simp [hood,hz,out]
  rw [pair,card_pair neq]

theorem sameNeighbour (R : I→I→Prop) (U : Finset I)
    (x y i : I) (hx : x∈U) (hy : y∈U)
    (a : (hood R (U.erase x) i).card=2) (b : (hood R (U.erase y) i).card=2) :
    R i x ↔ R i y := by
  classical
  have erase (t : I) : hood R (U.erase t) i=(hood R U i).erase t := by
    ext v
    simp only [hood,mem_filter,mem_erase]
    tauto
  have count (t : I) (ht : t∈U) (eq : (hood R (U.erase t) i).card=2) :
      R i t ↔ (hood R U i).card=3 := by
    rw [erase] at eq
    by_cases yes : R i t
    · rw [card_erase_of_mem (show t∈hood R U i by simp [hood,ht,yes])] at eq
      exact iff_of_true yes (by omega)
    · rw [erase_eq_of_notMem (show t∉hood R U i by simp [hood,yes])] at eq
      exact iff_of_false yes (by omega)
  exact (count x hx a).trans (count y hy b).symm

theorem notThree (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (r : ℕ) (lo : 5≤r) (uc : U.card=r+1)
    (small : ∀ V : Finset I,V⊆U → V.card<r → Bicolour R V)
    (x y z : I) (hx : x∈U) (hy : y∈U) (hz : z∈U) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (nx : ¬Bicolour R (U.erase x)) (ny : ¬Bicolour R (U.erase y)) (nz : ¬Bicolour R (U.erase z)) :
    False := by
  classical
  have deg (t : I) (ht : t∈U) (no : ¬Bicolour R (U.erase t)) (i : I) (hi : i∈U) (ne : i≠t) :=
    degreeTwo R sym (U.erase t) r lo (by rw [card_erase_of_mem ht,uc];omega)
      (fun V sub => small V (sub.trans (erase_subset _ _))) no i (mem_erase.mpr ⟨ne,hi⟩)
  have twins (i : I) (hi : i∈U) (ix : i≠x) (iy : i≠y) : R i x ↔ R i y :=
    sameNeighbour R U x y i hx hy (deg x hx nx i hi ix) (deg y hy ny i hi iy)
  have colour (W : Finset I) (s : W⊆U) (wc : W.card≤3) : Bicolour R W := small W s (by omega)
  have ir (i : I) (hi : i∈U) : ¬R i i := by
    obtain ⟨c,ok⟩:=colour {i} (by simpa using hi) (by simp)
    exact fun h => ok i (by simp) i (by simp) h rfl
  have non : ¬R x y := by
    intro edge
    have xz' := (sameNeighbour R U y z x hy hz (deg y hy ny x hx xy) (deg z hz nz x hx xz)).mp edge
    have zy := (twins z hz xz.symm yz.symm).mp (sym _ _ xz')
    obtain ⟨c,ok⟩:=colour {x,y,z} (by simp [insert_subset_iff,hx,hy,hz])
      (by rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz])
    have a:=ok x (by simp) y (by simp) edge
    have b:=ok x (by simp) z (by simp) xz'
    have d:=ok z (by simp) y (by simp) zy
    omega
  let V:=(U.erase z).erase x
  have sz : V.card<r := by
    rw [show V=(U.erase z).erase x from rfl,card_erase_of_mem (mem_erase.mpr ⟨xz,hx⟩),card_erase_of_mem hz]
    omega
  obtain ⟨c,ok⟩:=small V ((erase_subset _ _).trans (erase_subset _ _)) sz
  apply nz
  let f (i : I) := if i=x then y else i
  have lands (i) (hi : i∈U.erase z) : f i∈V := by
    unfold f
    split
    · exact mem_erase.mpr ⟨xy.symm,mem_erase.mpr ⟨yz,hy⟩⟩
    · exact mem_erase.mpr ⟨by assumption,hi⟩
  refine ⟨c ∘ f,fun i hi j hj h => ok _ (lands i hi) _ (lands j hj) ?_⟩
  unfold f
  split_ifs with a b
  · subst i;subst j;exact (ir _ hx h).elim
  · subst i
    exact sym _ _ ((twins j (mem_erase.mp hj).2 b (fun t => non (t ▸ h))).mp (sym _ _ h))
  · subst j
    exact (twins i (mem_erase.mp hi).2 a (fun t => non (sym _ _ (t ▸ h)))).mp h
  · exact h

end LongReturns.TightOdd
/- A palette for one extra vertex. Every obstructing g-set uses all
g colours. An unused vertex may take the colour of the second possible deletion. -/
namespace LongReturns.TightOdd
open Finset
variable {I : Type} [DecidableEq I]

set_option maxHeartbeats 1000000 in
theorem sharedPalette (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (g : ℕ) (lo : 5≤g) (size : U.card≤g+1)
    (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z) :
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j := by
  classical
  by_cases someBad : ∃ X : Finset I,X⊆U ∧ X.card≤g ∧ ¬Bicolour R X
  swap
  · exact ⟨fun _ => ⟨0,by omega⟩,fun Z sub sz h => (someBad ⟨Z,sub,sz,h⟩).elim⟩
  obtain ⟨X,sub,xc,fail⟩:=someBad
  have eq : X.card=g:=le_antisymm xc (by by_contra! h; exact fail (small X h))
  let idx : X ≃ Fin g:=Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])
  have deletion (Z : Finset I) (sz : Z.card=g) (s : Z⊆U) (i : I) (hi : i∈U) (miss : i∉Z) :
      U.card=g+1 ∧ U.erase i=Z := by
    have sube : Z⊆U.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun e => miss (e ▸ hj),s hj⟩
    have h:=card_le_card sube
    rw [card_erase_of_mem hi] at h
    exact ⟨by omega,(eq_of_subset_of_card_le sube (by rw [card_erase_of_mem hi];omega)).symm⟩
  have target : ∃ x : X,∀ y : X,¬Bicolour R (U.erase y.val) → U.card=g+1 → y=x := by
    by_cases alt : ∃ x : X,¬Bicolour R (U.erase x.val) ∧ U.card=g+1
    · obtain ⟨x,bad,uc⟩:=alt
      obtain ⟨z,hz,zx⟩ : ∃ z∈U,z∉X := by
        by_contra! incl
        have :=card_le_card (show U⊆X from fun z hz => incl z hz)
        omega
      have out : ¬Bicolour R (U.erase z) := by rwa [(deletion X eq sub z hz zx).2]
      refine ⟨x,?_⟩
      intro y b _
      by_contra ne
      exact notThree R sym U g lo uc (fun V _ => small V) z x.val y.val hz (sub x.property)
        (sub y.property) (fun e => zx (e.symm ▸ x.property)) (fun e => zx (e.symm ▸ y.property))
        (fun e => ne (Subtype.ext e.symm)) out bad b
    · exact ⟨idx.symm ⟨0,by omega⟩,fun y b h => (alt ⟨y,b,h⟩).elim⟩
  obtain ⟨x,hx⟩:=target
  let key (a : I) := if h : a∈X then idx ⟨a,h⟩ else idx x
  refine ⟨key,?_⟩
  intro Z s sz b j
  have zc : Z.card=g:=le_antisymm sz (by by_contra! h;exact b (small Z h))
  let y:=idx.symm j
  by_cases keep : y.val∈Z
  · exact ⟨y.val,keep,by simp [key,y.property,y]⟩
  obtain ⟨uc,del⟩:=deletion Z zc s _ (sub y.property) keep
  have same:=hx y (by rwa [del]) uc
  obtain ⟨z,hz,zx⟩ : ∃ z∈U,z∉X := by
    by_contra! incl
    have :=card_le_card (show U⊆X from fun z hz => incl z hz)
    omega
  have dz : z≠y.val:=fun e => zx (e.symm ▸ y.property)
  refine ⟨z,by rw [←del];exact mem_erase.mpr ⟨dz,hz⟩,?_⟩
  simp [key,zx,←same,y]

end LongReturns.TightOdd
/- If every obstructing g-set sees all g colours, there are g-1
independent equations. This step does not need strong connectivity. -/
namespace LongReturns.TightOdd
open Finset ChromaticFive OddCycle
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 1200000 in
omit [DecidableEq Q] in
theorem evade (M : DFA α Q) (hs : M.IsSynchronizing) (g : ℕ) (lo : 2≤g)
    (key : Q→Fin g) (t : Fin g→Q) :
    ∃ v : List α,v.length≤Fintype.card Q-(g-1) ∧
      ¬Function.Surjective (fun i => key (M.evalFrom (t i) v)) := by
  classical
  by_cases onto : Function.Surjective key
  swap
  · exact ⟨[],Nat.zero_le _,fun h => onto (fun i => by obtain ⟨j,hj⟩:=h i; exact ⟨t j,hj⟩)⟩
  let c := key
  let S : Finset (Fin g) := univ.erase ⟨0,by omega⟩
  have sc : S.card=g-1 := by simp [S]
  have pos : S.Nonempty:=card_pos.mp (by omega)
  have small : S.card<g:=by omega
  let _ : Nonempty S := ⟨⟨pos.choose,pos.choose_spec⟩⟩
  let f (i : S) (q : Q) : ℚ := (if c q=i.val then (g:ℚ) else 0)-1
  have kp : (2:ℚ)≤g := by exact_mod_cast lo
  have nz (i : S) (q : Q) : f i q≠0 := by unfold f;split <;> linarith
  have li : LinearIndependent ℚ f := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro a h i
    obtain ⟨u,out⟩ : ∃ u,u∉S := by
      by_contra! full
      have eq : S=univ := eq_univ_of_forall full
      simp [eq] at small
    obtain ⟨q,hq⟩ := (show Function.Surjective c from onto) u
    have miss (j : S) : u≠j.val := by intro eq;exact out (eq ▸ j.property)
    have total : (∑ j,a j)=0 := by
      have eval := congrFun h q
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hq,miss] using eval
    obtain ⟨z,hz⟩ := (show Function.Surjective c from onto) i.val
    have eval := congrFun h z
    have eq : a i * (g:ℚ)=0 := by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f,hz,Subtype.val_inj,mul_sub,
        mul_ite,mul_zero,mul_one,sum_sub_distrib,Finset.sum_ite_eq,mem_univ,if_true,total,sub_zero,Pi.zero_apply] using eval
    exact (mul_eq_zero.mp eq).resolve_right (by linarith)
  obtain ⟨w,x,wl,bad⟩ := CommonCore.breakFamily g (by omega) M hs f t nz li
  rw [Fintype.card_coe,sc] at wl
  refine ⟨w,wl,?_⟩
  let D (i : Fin g) := c (M.evalFrom (t i) w)
  intro surj
  have ontoD : Function.Surjective D:=surj
  have inj:= (Finite.injective_iff_surjective.mpr ontoD)
  obtain ⟨i,hi⟩ := ontoD x.val
  have form (j : Fin g) : f x (M.evalFrom (t j) w) = (if j=i then (g:ℚ) else 0)-1 := by
    change (if D j=x.val then (g:ℚ) else 0)-1=_
    simp only [←hi,inj.eq_iff]
  apply bad
  simp [form,Finset.sum_sub_distrib]

set_option maxHeartbeats 1000000 in
theorem paletteStep (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g : ℕ) (large : 3≤g) (odd : g%2=1)
    (B : ℕ) (paint : Paint M id (g-1) B)
    (key : Q→Fin g)
    (covers : ∀ Z : Finset Q, Z⊆univ.image (fun q => M.evalFrom q u) → Z.card≤g →
      ¬Bicolour (fun x y => ¬Cheap M B x y) Z → ∀ j,∃ x∈Z,key x=j) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  classical
  let R (x y : Q):= ¬Cheap M B x y
  let S (x y : Q):= ¬Cheap M (B+u.length+(Fintype.card Q-(g-1))) x y
  intro X xc
  suffices Bicolour S X by
    obtain ⟨col,ok⟩:=this
    exact ⟨col,fun x hx y hy eq => by by_contra h;exact ok x hx y hy h eq⟩
  apply OddCycle.extend S (fun _ _ h p => h p.symm) X (g-1) (by omega) (by omega)
  intro Y _ yc
  by_cases low : Y.card<g
  · obtain ⟨col,ok⟩:=paint Y (by omega)
    exact ⟨col,fun x hx y hy h eq => h (SplitWindow.inc (ok x hx y hy eq) (by omega))⟩
  have eq : Y.card=g:=by omega
  let idx : Fin g ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,avoid⟩:=evade M hs g (by omega) (fun q => key (M.evalFrom q u)) (fun i => (idx i).val)
  let b (x : Q) := M.evalFrom (M.evalFrom x v) u
  let p (i : Fin g):=b (idx i).val
  let Z:=univ.image p
  have zc : Z.card≤g:=card_image_le.trans (by simp)
  have colorZ : Bicolour R Z := by
    by_contra bad
    have sub : Z ⊆ univ.image (fun q => M.evalFrom q u) := by
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      exact mem_image_of_mem _ (mem_univ (M.evalFrom (idx i).val v))
    apply avoid
    intro j
    obtain ⟨x,hx,eqx⟩:=covers Z sub zc bad j
    obtain ⟨i,_,rfl⟩:=mem_image.mp hx
    exact ⟨i,eqx⟩
  obtain ⟨col,ok⟩:=colorZ
  have mem (x : Q) (hx : x∈Y) : b x∈Z :=
    mem_image.mpr ⟨idx.symm ⟨x,hx⟩,mem_univ _,by simp [p]⟩
  refine ⟨col ∘ b,?_⟩
  intro x hx y hy h
  apply ok _ (mem x hx) _ (mem y hy)
  rintro ⟨w,wl,act⟩
  exact h ⟨v++u++w,by simp only [List.length_append];omega,by
    simpa only [DFA.evalFrom_of_append,DFA.evalFrom_cons,b] using act⟩

end LongReturns.TightOdd
/- In a strongly connected machine, replace an odd collision fee
by a linear test on a low-rank word. -/
namespace LongReturns.AffinePrices
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem payRank (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (r B : ℕ) (ge : r≤Fintype.card Q)
    (rank : (univ.image (fun q => M.evalFrom q u)).card≤r) (paint : Paint M id r B) :
    PairIn M 2 (B+u.length+Fintype.card Q-1) := by
  obtain ⟨e,_,c,entry⟩:=LowWord.label M u _ ge rank
  exact pay M hs e c u entry _ (pull M e _ _ paint)

end LongReturns.AffinePrices
/- Unconditional palette escape, at any odd g with at most g+1 labels. -/
namespace LongReturns.TightOdd
open Finset OddCycle ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem oneExtra (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g : ℕ) (large : 5≤g) (odd : g%2=1)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤g+1)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  let R (x y : Q):= ¬Cheap M B x y
  have small (Z : Finset Q) (h : Z.card<g) : Bicolour R Z := by
    obtain ⟨col,ok⟩:=paint Z (by omega)
    exact ⟨col,fun i hi j hj r eq => r (ok i hi j hj eq)⟩
  obtain ⟨key,ok⟩:=sharedPalette R (fun _ _ h p => h p.symm) _ g large size small
  exact paletteStep M hs u g (by omega) odd B paint key ok

end LongReturns.TightOdd
/- Prices from one extra label. No connectivity assumption. -/
namespace LongReturns.ExtraPrices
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
      w.length+32≤7*b.length+5*u5.length+11*Fintype.card Q := by
  have p5:=start M hs u5 5 (by decide) (by omega) r5
  obtain ⟨u4,l4,r4⟩:=advanceOdd M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 6 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advanceOdd M 4 _ p4 u4 r4
  have p3:=reuse M hs b 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p4
  obtain ⟨u2,l2,r2⟩:=advanceOdd M 3 _ p3 u3 r3
  have paint:=TightOdd.oneExtra M hs b 5 (by decide) (by decide) rank _
    (OddCycle.fourPaint M _ p3)
  have p2:=AffinePrices.payRank M hs b 6 _ (by omega) rank paint
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem six (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 6≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤17*b.length+16*Fintype.card Q-57 := by
  have p:=start M hs b 6 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 6 _ p b rank
  obtain ⟨w,hw,wl⟩:=sixTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem sevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+54≤7*b.length+10*u6.length+16*Fintype.card Q := by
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
  have paint:=TightOdd.oneExtra M hs u6 5 (by decide) (by decide) r6 _
    (OddCycle.fourPaint M _ p3)
  have p2:=AffinePrices.payRank M hs u6 6 _ (by omega) r6 paint
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤27*b.length+26*Fintype.card Q-114 := by
  have p:=start M hs b 7 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 7 _ p b rank
  obtain ⟨w,hw,wl⟩:=sevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem eightTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+111≤16*b.length+12*u7.length+27*Fintype.card Q := by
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
  have paint:=TightOdd.oneExtra M hs b 7 (by decide) (by decide) rank _
    (OddCycle.sixPaint M _ _ p3 p5)
  have p2:=AffinePrices.payRank M hs b 8 _ (by omega) rank paint
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤40*b.length+39*Fintype.card Q-195 := by
  have p:=start M hs b 8 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem nineTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+184≤20*b.length+20*u8.length+39*Fintype.card Q := by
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
  have paint:=TightOdd.oneExtra M hs u8 7 (by decide) (by decide) r8 _
    (OddCycle.sixPaint M _ _ p3 p5)
  have p2:=AffinePrices.payRank M hs u8 8 _ (by omega) r8 paint
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤60*b.length+59*Fintype.card Q-344 := by
  have p:=start M hs b 9 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 9 _ p b rank
  obtain ⟨w,hw,wl⟩:=nineTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxRecDepth 4096 in
theorem tenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+330≤36*b.length+25*u9.length+60*Fintype.card Q := by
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
  have paint:=TightOdd.oneExtra M hs b 9 (by decide) (by decide) rank _
    (OddCycle.eightPaint M _ _ _ p3 p5 p7)
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) rank paint
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length≤86*b.length+85*Fintype.card Q-555 := by
  have p:=start M hs b 10 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advanceOdd M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.ExtraPrices
/- A purely graph-theoretic premise, independent of the automaton.
The proof of this premise via odd-girth homomorphisms is in the notes. -/
namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive TightOdd LowWord.Reuse
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def Cover (g r : ℕ) : Prop :=
  ∀ {I : Type} [DecidableEq I] (R : I→I→Prop), (∀ x y,R x y → R y x) →
    ∀ U : Finset I, U.card≤r →
    (∀ Z : Finset I, Z.card<g → Bicolour R Z) →
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j

def Boundary : Prop := Cover 7 11 ∧ Cover 9 11

theorem step (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (g r : ℕ) (large : 3≤g) (odd : g%2=1)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤r) (graph : Cover g r)
    (B : ℕ) (paint : Paint M id (g-1) B) :
    Paint M id (g+1) (B+u.length+(Fintype.card Q-(g-1))) := by
  let R (x y : Q):= ¬Cheap M B x y
  have small (Z : Finset Q) (h : Z.card<g) : Bicolour R Z := by
    obtain ⟨col,ok⟩:=paint Z (by omega)
    exact ⟨col,fun i hi j hj r eq => r (ok i hi j hj eq)⟩
  obtain ⟨key,ok⟩:=graph R (fun _ _ h p => h p.symm) _ size small
  exact paletteStep M hs u g large odd B paint key ok

private theorem advanceOdd (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu



set_option maxRecDepth 4096 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (graph : Boundary) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+505≤47*b.length+36*u10.length+82*Fintype.card Q := by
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
  have eight:=step M hs b 7 11 (by decide) (by decide) rank graph.1 _
    (sixPaint M _ _ p3 p5)
  have small:=step M hs b 9 11 (by decide) (by decide) rank graph.2 _ eight
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) r10 small
  obtain ⟨w,wl,hw⟩:=advanceOdd M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.Palette55
/- Summation over the upper odd sizes. The graph premise is explicit.
The collision fees paid by the actual route remain separate. -/
namespace LongReturns.Palette55
open Finset OddCycle ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem upperPaint (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (r p h : ℕ) (ph : p≤h) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤r)
    (graph : ∀ i,p≤ i → i < h → Cover (2*i+3) r)
    (B : ℕ→ℕ) (price : ∀ i,i <p → PairIn M (2*i+3) (B (2*i+3))) :
    ∃ L : ℕ, Paint M id (2*h+2) L ∧
      L+(h-p)*(h+p+1)=oddFee B p+(h-p)*(u.length+Fintype.card Q) := by
  induction h,ph using Nat.le_induction with
  | base => exact ⟨_,paintOdd M B p price,by simp⟩
  | succ h ph ih =>
    obtain ⟨L,cost,fee⟩:=ih (by omega) (fun i pi hi => graph i pi (by omega))
    have next:=step M hs u (2*h+3) r (by omega) (by omega) size (graph h ph (by omega)) L cost
    refine ⟨_,next,?_⟩
    have diff : Fintype.card Q-(2*h+3-1)+(2*h+2)=Fintype.card Q:=by omega
    have ar : (h+1-p)*(h+1+p+1)=(h-p)*(h+p+1)+(2*h+2) := by
      rw [show h+1-p=h-p+1 by omega]
      have hp : h-p+p=h := by omega
      nlinarith
    rw [ar,show h+1-p=h-p+1 by omega,add_mul,one_mul]
    omega

theorem route (M : DFA α Q) (hs : M.IsSynchronizing) (u : List α)
    (p h : ℕ) (ph : p≤h) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (graph : ∀ i,p≤ i → i < h → Cover (2*i+3) (2*h+2))
    (B : ℕ→ℕ) (price : ∀ i,3≤ i → i ≤ 2*h+2 → PairIn M i (B i)) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1+(h-p)*(h+p+1)≤2*u.length+allFee B (2*h)+oddFee B p+
        (h-p)*(u.length+Fintype.card Q)+Fintype.card Q := by
  obtain ⟨L,paint,fee⟩:=upperPaint M hs u _ p h ph ge size graph B (fun i hi => price _ (by omega) (by omega))
  have last:=AffinePrices.payRank M hs u _ L ge size paint
  obtain ⟨v,vl,hv⟩:=OddCycle.reduce M B (2*h) price _ size
  obtain ⟨t,tl,ht⟩:=ChromaticFive.drop M 2 _ last _ hv
  refine ⟨u++v++t,sync_of_one M (by simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using ht),?_⟩
  simp only [List.length_append]
  omega

/-- The graph premise follows on paper from Corollary 5 of
Beaudou, Foucaud and Naserasr. It is kept explicit in Lean. -/
def ShortOddCover : Prop :=
  ∀ g r : ℕ,3≤g → g%2=1 → r+3≤2*g → Cover g r

theorem topHalf (graph : ShortOddCover) (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (h : ℕ) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (B : ℕ→ℕ) (price : ∀ i,3≤ i → i ≤ 2*h+2 → PairIn M i (B i)) :
    let p:=(h+1)/2
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1+(h-p)*(h+p+1)≤2*u.length+allFee B (2*h)+oddFee B p+
        (h-p)*(u.length+Fintype.card Q)+Fintype.card Q := by
  exact route M hs u ((h+1)/2) h (by omega) ge size
    (fun i pi _ => graph (2*i+3) (2*h+2) (by omega) (by omega) (by omega)) B price

theorem boundaryOfCover (graph : ShortOddCover) : Boundary :=
  ⟨graph 7 11 (by decide) (by decide) (by decide),graph 9 11 (by decide) (by decide) (by decide)⟩

end LongReturns.Palette55
/- A three-arm bound in a component outside a shortest odd cycle.
Walks carry only the parity of their two endpoint labels. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} {R : I → I → Prop} {c : I → Fin 2} {n m : ℕ} {x y z : I}

def Road (R : I → I → Prop) (c : I → Fin 2) (n : ℕ) (x y : I) :=
  Walk R n x y ∧ ((c x).val+n)%2=(c y).val

theorem Road.nil (x : I) : Road R c 0 x x :=
  ⟨.nil x,by have := (c x).isLt; omega⟩

theorem Road.one (h : R x y) (ne : c x≠c y) : Road R c 1 x y := by
  have a:=(c x).isLt
  have b:=(c y).isLt
  have d : (c x).val≠(c y).val:=fun e => ne (Fin.ext e)
  exact ⟨.one h,by omega⟩

theorem Road.rev (s : ∀ i j,R i j → R j i) (p : Road R c n x y) : Road R c n y x :=
  ⟨p.1.rev s,by have := p.2; have := (c x).isLt; omega⟩

theorem Road.cat (p : Road R c n x y) (q : Road R c m y z) : Road R c (n+m) x z :=
  ⟨p.1.cat q.1,by have a:=p.2; have b:=q.2; omega⟩

def Arms (R : I → I → Prop) (c : I → Fin 2) (n : ℕ) (x y z : I) :=
  ∃ (b : I) (i j k : ℕ),i+j+k<n ∧ Road R c i x b ∧ Road R c j y b ∧ Road R c k z b

theorem Arms.rot (h : Arms R c n x y z) : Arms R c n y z x := by
  obtain ⟨b,i,j,k,d,p,q,u⟩:=h
  exact ⟨b,j,k,i,by omega,q,u,p⟩

theorem Arms.step (p : Road R c 1 x y) {w : I} (h : Arms R c n y z w) :
    Arms R c (n+1) x z w := by
  obtain ⟨b,i,j,k,d,r,q,u⟩:=h
  exact ⟨b,1+i,j,k,by omega,p.cat r,q,u⟩

theorem Arms.double (s : ∀ i j,R i j → R j i) (p : Road R c 1 x y)
    (h : Arms R c n y y z) : Arms R c (n+1) x x z := by
  obtain ⟨b,i,j,k,d,r,q,u⟩:=h
  exact ⟨x,0,0,k+(i+1),by omega,.nil x,.nil x,u.cat ((r.rev s).cat (p.rev s))⟩

variable [DecidableEq I]

def TreeBound (R : I → I → Prop) (c : I → Fin 2) (T : Finset I) :=
  ∀ x∈T,∀ y∈T,∀ z∈T,Arms R c T.card x y z

theorem grow (s : ∀ i j,R i j → R j i) {T : Finset I} (h : TreeBound R c T)
    (out : x∉T) (atY : y∈T) (p : Road R c 1 x y) : TreeBound R c (insert x T) := by
  intro a ha b hb d hd
  rw [card_insert_of_notMem out]
  simp only [mem_insert] at ha hb hd
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hd with hd|hd <;> subst_vars
  · exact ⟨_,0,0,0,by omega,.nil _,.nil _,.nil _⟩
  · exact Arms.double s p (h y atY y atY _ hd)
  · exact (Arms.double s p (h y atY y atY _ hb)).rot
  · exact Arms.step p (h y atY _ hb _ hd)
  · exact (Arms.double s p (h y atY y atY _ ha)).rot.rot
  · exact (Arms.step p (h y atY _ hd _ ha)).rot.rot
  · exact (Arms.step p (h y atY _ ha _ hb)).rot
  · obtain ⟨v,i,j,k,l,r,q,u⟩:=h a ha b hb d hd
    exact ⟨v,i,j,k,by omega,r,q,u⟩

theorem piece (s : ∀ i j,R i j → R j i) (X : Finset I) (ne : X.Nonempty)
    (ok : ∀ i∈X,∀ j∈X,R i j → c i≠c j) :
    ∃ T : Finset I,T.Nonempty ∧ T⊆X ∧ TreeBound R c T ∧
      ∀ x∈X,∀ y∈T,R x y → x∈T := by
  classical
  obtain ⟨a,ha⟩:=ne
  let F:=X.powerset.filter fun T => a∈T ∧ TreeBound R c T
  have non : F.Nonempty := by
    refine ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simp,?_⟩⟩
    intro x hx y hy z hz
    simp only [mem_singleton] at hx hy hz
    subst x; subst y; subst z
    exact ⟨a,0,0,0,by simp,.nil _,.nil _,.nil _⟩
  obtain ⟨T,ht,maximal⟩:=exists_max_image F card non
  obtain ⟨sub,atA,b⟩:=mem_filter.mp ht
  have st:=mem_powerset.mp sub
  refine ⟨T,⟨a,atA⟩,st,b,?_⟩
  intro x hx y hy e
  by_contra out
  have h : insert x T ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx st),
    mem_insert_of_mem atA,grow s b out hy (.one e (ok x hx y (st hy) e))⟩
  have w:=maximal _ h
  rw [card_insert_of_notMem out] at w
  omega

end LongReturns.OddProjection

/- Lift the boundary leaves to the double cover of a shortest odd cycle.
Three paths with total length below g prevent winding around the double cover. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} {R : I → I → Prop} {c : I → Fin 2} {g : ℕ}

structure Ring (R : I → I → Prop) (g : ℕ) (v : ℕ → I) : Prop where
  odd : g%2=1
  close : v g=v 0
  edge : ∀ i,i<g → R (v i) (v (i+1))
  short : ∀ n,n<g → ¬ClosedOdd R n

def Rep (g i a : ℕ) := a=i ∨ a=i+g ∨ a=i+2*g

variable {v : ℕ → I}

theorem Ring.arc (h : Ring R g v) (i j : ℕ) (ij : i≤j) (jr : j≤g) :
    Walk R (j-i) (v i) (v j) := by
  refine ⟨fun t => v (i+t),rfl,by simp only [Nat.add_sub_of_le ij],?_⟩
  exact fun t ht => h.edge _ (by omega)

theorem Ring.dist (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {i j n : ℕ} (ij : i≤j) (jr : j<g) (p : Walk R n (v i) (v j)) :
    ((j-i+n)%2=1 → g≤j-i+n) ∧ ((j-i+n)%2=0 → j-i≤n) := by
  constructor
  · intro odd
    by_contra! lt
    exact h.short _ lt ⟨odd,_,(h.arc i j ij jr.le).cat (p.rev s)⟩
  · intro ev
    by_contra! lt
    have back:=h.arc j g jr.le le_rfl
    rw [h.close] at back
    have od:=h.odd
    exact h.short (i-0+n+(g-j)) (by omega)
      ⟨by omega,_,((h.arc 0 i (Nat.zero_le _) (by omega)).cat p).cat back⟩

private theorem lengths {i j n a b : ℕ} (ij : i≤j) (jr : j<g) (odd : g%2=1)
    (l : (j-i+n)%2=1 → g≤j-i+n) (r : (j-i+n)%2=0 → j-i≤n)
    (a0 : Rep g i a) (b0 : Rep g j b) (par : (a+n)%2=b%2) :
    (a+n<b+2*g → a≤b+n) ∧ (b+n<a+2*g → b≤a+n) := by
  rcases a0 with rfl|rfl|rfl <;> rcases b0 with rfl|rfl|rfl <;> omega

theorem Ring.bound (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {i j n a b : ℕ} (ig : i<g) (jg : j<g) (p : Walk R n (v i) (v j))
    (u : Rep g i a) (w : Rep g j b) (par : (a+n)%2=b%2) :
    a+n<b+2*g → a≤b+n := by
  rcases le_total i j with d|d
  · obtain ⟨l,r⟩:=h.dist s d jg p
    exact (lengths d jg h.odd l r u w par).1
  · obtain ⟨l,r⟩:=h.dist s d ig (p.rev s)
    exact (lengths d ig h.odd l r w u (by omega)).2

theorem reps (odd : g%2=1) {i j : ℕ} (hi : i<g) (hj : j<g) (a b : ℕ) :
    ∃ u : ℕ, Rep g j u ∧ i≤u ∧ u ≤ i+2*g ∧ (u+a)%2=(i+g+b)%2 := by
  by_cases eq : (j+g+a)%2=(i+g+b)%2
  · exact ⟨j+g,Or.inr (Or.inl rfl),by omega⟩
  by_cases le : i≤j
  · exact ⟨j,Or.inl rfl,by omega⟩
  exact ⟨j+2*g,Or.inr (Or.inr rfl),by omega⟩

theorem Ring.across (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {x y : I} {i j n a b : ℕ} (ig : i<g) (jg : j<g) (px : R x (v i)) (py : R y (v j))
    (u : Rep g i a) (w : Rep g j b) (par : (a+(c x).val)%2=(b+(c y).val)%2)
    (p : Road R c n x y) (lim : a+(n+2)<b+2*g) : a≤b+(n+2) := by
  have q:=((Walk.one (s _ _ px)).cat p.1).cat (Walk.one py)
  rw [show 1+n+1=n+2 by omega] at q
  have r:=p.2
  exact h.bound s ig jg q u w (by omega) lim

variable [DecidableEq I]
set_option maxHeartbeats 1300000 in
theorem Ring.near (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {T : Finset I} (size : T.card+3≤g) (tree : TreeBound R c T)
    {o x y : I} {i j k a b : ℕ} (ho : o∈T) (hx : x∈T) (hy : y∈T)
    (hi : i<g) (hj : j<g) (hk : k<g)
    (po : R o (v i)) (px : R x (v j)) (py : R y (v k))
    (u : Rep g j a) (w : Rep g k b)
    (au : i≤a) (av : a ≤ i+2*g) (bu : i≤b) (bv : b ≤ i+2*g)
    (pa : (a+(c x).val)%2=(i+g+(c o).val)%2)
    (pb : (b+(c y).val)%2=(i+g+(c o).val)%2) : a<b+g := by
  obtain ⟨t,l,m,n,lim,r,p,q⟩:=tree o ho x hx y hy
  have base : Rep g i (i+g):=Or.inr (Or.inl rfl)
  have A:=h.across s hj hi px po u base pa (p.cat (r.rev s)) (by omega)
  have B:=h.across s hi hk po py base w pb.symm (r.cat (q.rev s)) (by omega)
  have D:=h.across s hj hk px py u w (pa.trans pb.symm) (p.cat (q.rev s)) (by omega)
  omega

end LongReturns.OddProjection

/- Extend leaf coordinates to the remaining vertices by a minimum over walks. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} [DecidableEq I] {R : I → I → Prop} {c : I → Fin 2}
  {g : ℕ} {v : ℕ → I}

def residue (g : ℕ) (h : 0<g) (a : ℕ) : Fin g := ⟨a%g,Nat.mod_lt _ h⟩

theorem residue_rep (h : 0<g) (i : Fin g) {a : ℕ} (u : Rep g i.val a) :
    residue g h a=i := by
  apply Fin.ext
  change a%g=i.val
  rcases u with rfl|rfl|rfl
  · exact Nat.mod_eq_of_lt i.isLt
  · rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
  · rw [two_mul,←Nat.add_assoc,Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]

theorem residue_adj (h : 0<g) {a b : ℕ} (e : a+1=b ∨ b+1=a) :
    Adj (residue g h a) (residue g h b) := by
  have one (x : ℕ) : x%g+1=(x+1)%g ∨ ((x+1)%g=0 ∧ x%g+1=g) := by
    rw [←Nat.mod_add_mod]
    have lt:=Nat.mod_lt x h
    by_cases sm : x%g+1<g
    · left; exact (Nat.mod_eq_of_lt sm).symm
    · right; rw [show x%g+1=g by omega,Nat.mod_self]; exact ⟨rfl,rfl⟩
  unfold Adj residue
  simp only
  rcases e with rfl|rfl
  · exact (one _).elim Or.inl (fun q=>Or.inr (Or.inr (Or.inr q)))
  · exact (one _).elim (fun q=>Or.inr (Or.inl q)) (fun q=>Or.inr (Or.inr (Or.inl q)))

set_option maxHeartbeats 1800000 in
theorem Ring.paintPiece (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    {T : Finset I} (size : T.card+3≤g) (tree : TreeBound R c T)
    (ok : ∀ x∈T,∀ y∈T,R x y → c x≠c y) :
    ∃ f : I → Fin g,(∀ x∈T,∀ y∈T,R x y → Adj (f x) (f y)) ∧
      ∀ x∈T,∀ j : Fin g,R x (v j.val) → Adj (f x) j := by
  classical
  have pos : 0<g:=by omega
  by_cases hit : ∃ o∈T,∃ i : Fin g,R o (v i.val)
  swap
  · refine ⟨fun x=>⟨(c x).val,by have := (c x).isLt; omega⟩,?_,?_⟩
    · intro x hx y hy e
      have a:=(c x).isLt
      have b:=(c y).isLt
      have ne : (c x).val≠(c y).val:=fun d => ok x hx y hy e (Fin.ext d)
      unfold Adj; simp only; omega
    · intro x hx j e
      exact (hit ⟨x,hx,j,e⟩).elim
  obtain ⟨o,ho,i,po⟩:=hit
  choose a rep lo hi pc using fun (x : I) (j : Fin g) =>
    reps h.odd i.isLt j.isLt (c x).val (c o).val
  let P (x : I) (m : ℕ) := ∃ y∈T,∃ j : Fin g,R y (v j.val) ∧
    ∃ n : ℕ,Road R c n y x ∧ m=a y j+n+1
  have opt (x : I) : ∃ m : ℕ,x∈T → P x m ∧ ∀ t,P x t → m≤t := by
    by_cases hx : x∈T
    · obtain ⟨z,l,b,d,_,r,p,_⟩:=tree o ho x hx o ho
      have ex : ∃ m,P x m:=⟨_,o,ho,i,po,_,r.cat (p.rev s),rfl⟩
      exact ⟨Nat.find ex,fun _=>⟨Nat.find_spec ex,fun t ht=>Nat.find_min' ex ht⟩⟩
    exact ⟨0,fun q=>(hx q).elim⟩
  choose H good using opt
  have par (x : I) (hx : x∈T) : (H x+(c x).val)%2=(i.val+g+(c o).val+1)%2 := by
    obtain ⟨y,_,j,_,n,p,eq⟩:=(good x hx).1
    have l:=pc y j
    have r:=p.2
    omega
  have upper (x : I) (hx : x∈T) (y : I) (hy : y∈T) (e : R x y) : H y≤H x+1 := by
    obtain ⟨t,ht,j,q,n,p,eq⟩:=(good x hx).1
    exact (good y hy).2 _ ⟨t,ht,j,q,_,p.cat (.one e (ok x hx y hy e)),by omega⟩
  refine ⟨fun x=>residue g pos (H x),?_,?_⟩
  · intro x hx y hy e
    have l:=upper x hx y hy e
    have r:=upper y hy x hx (s _ _ e)
    have b:=par x hx
    have d:=par y hy
    have ne : (c x).val≠(c y).val:=fun q=>ok x hx y hy e (Fin.ext q)
    have u:=(c x).isLt
    have w:=(c y).isLt
    exact residue_adj pos (by omega)
  intro x hx j q
  have ceiling:= (good x hx).2 (a x j+0+1) ⟨x,hx,j,q,0,.nil x,rfl⟩
  obtain ⟨y,hy,k,e,n,p,eq⟩:=(good x hx).1
  have r:=h.near s size tree ho hx hy i.isLt j.isLt k.isLt po q e
    (rep x j) (rep y k) (lo x j) (hi x j) (lo y k) (hi y k) (pc x j) (pc y k)
  have lower : a x j≤a y k+(n+2) := by
    by_cases lg : g≤n+2
    · omega
    exact h.across s j.isLt k.isLt q e (rep x j) (rep y k)
      ((pc x j).trans (pc y k).symm) (p.rev s) (by omega)
  have b:=par x hx
  have d:=pc x j
  have diff : H x+1=a x j ∨ a x j+1=H x:=by omega
  exact (residue_rep pos j (rep x j)) ▸ (show Adj (residue g pos (H x))
    (residue g pos (a x j)) from residue_adj pos diff)

end LongReturns.OddProjection

/- A short graph of odd girth g maps to the g-cycle. This proves the
colour coverage needed for every odd palette on at most 2g-3 vertices.
See also Beaudou, Foucaud and Naserasr, Discrete Applied Mathematics
319 (2022), Corollary 5. We follow the direct proof in section 55. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} [DecidableEq I] {R : I → I → Prop} {g : ℕ} {v : ℕ → I}

theorem Ring.outside (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    (X : Finset I) (size : X.card+3≤g) (c : I→Fin 2)
    (ok : ∀ x∈X,∀ y∈X,R x y → c x≠c y) :
    ∃ f : I → Fin g,(∀ x∈X,∀ y∈X,R x y → Adj (f x) (f y)) ∧
      ∀ x∈X,∀ j : Fin g,R x (v j.val) → Adj (f x) j := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _=>⟨0,by omega⟩,by simp,by simp⟩
    obtain ⟨T,tn,sub,tree,closed⟩:=piece s X ne ok
    have sz:=card_le_card sub
    obtain ⟨f,ff,fv⟩:=h.paintPiece s (by omega : T.card+3≤g) tree
      (fun x hx y hy=>ok x (sub hx) y (sub hy))
    have less : X \ T ⊂ X := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨x,hx⟩:=tn
      exact fun l=>(mem_sdiff.mp (l (sub hx))).2 hx
    obtain ⟨b,bb,bv⟩:=ih _ less (by have :=card_lt_card less; omega)
      (fun x hx y hy=>ok x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    refine ⟨fun x => if x∈T then f x else b x,?_,?_⟩
    · intro x hx y hy e
      by_cases a : x∈T
      · have d:=closed y hy x a (s _ _ e)
        simp only [if_pos a,if_pos d]
        exact ff x a y d e
      have d : y∉T:=fun l=>a (closed x hx y l e)
      simp only [if_neg a,if_neg d]
      exact bb x (mem_sdiff.mpr ⟨hx,a⟩) y (mem_sdiff.mpr ⟨hy,d⟩) e
    · intro x hx j e
      by_cases a : x∈T
      · simpa only [if_pos a] using fv x a j e
      · simpa only [if_neg a] using bv x (mem_sdiff.mpr ⟨hx,a⟩) j e

theorem projection (s : ∀ i j,R i j → R j i) (ge : 3≤g) (odd : g%2=1)
    (U : Finset I) (sz : U.card+3≤2*g) (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z)
    (C : Finset I) (sub : C⊆U) (eq : C.card=g) (bad : ¬Bicolour R C) :
    ∃ key : I → Fin g,∀ x∈U,∀ y∈U,R x y → Adj (key x) (key y) := by
  classical
  have pos : 0<g:=by omega
  let a : Fin g ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  let E (i j : Fin g) := R (a i).val (a j).val
  have sym : ∀ i j,E i j → E j i:=fun _ _=>s _ _
  have low (Z : Finset (Fin g)) (z : Z.card<g) : Bicolour E Z := by
    let b (i : Fin g):=(a i).val
    obtain ⟨c,hc⟩:=small (Z.image b) (lt_of_le_of_lt card_image_le z)
    exact ⟨c ∘ b,fun i hi j hj=>hc _ (mem_image_of_mem b hi) _ (mem_image_of_mem b hj)⟩
  have fail : ¬∃ col : Fin g→Fin 2,∀ i j,E i j → col i≠col j := by
    rintro ⟨c,ok⟩
    apply bad
    refine ⟨fun x=> if h : x∈C then c (a.symm ⟨x,h⟩) else 0,?_⟩
    intro x hx y hy e
    simp only [dif_pos hx,dif_pos hy]
    apply ok
    simpa only [E,Equiv.apply_symm_apply] using e
  obtain ⟨f,go,back⟩:=rigid E E sym sym (fun _ _ p=>p) low fail
  let F:=f.trans a
  let w (i : ℕ):=(F (residue g pos i)).val
  have ring : Ring R g w := by
    refine ⟨odd,?_,?_,fun n l=>noShort R small n l⟩
    · have p : residue g pos g=residue g pos 0:=by apply Fin.ext; simp [residue]
      simp only [w,p]
    · intro i _
      exact go _ _ (residue_adj pos (Or.inl rfl : i+1=i+1 ∨ i+1+1=i))
  let X:=U \ C
  have xc : X.card+3≤g:=by
    have ss:=card_le_card sub
    rw [show X=U \ C from rfl,card_sdiff_of_subset sub]; omega
  obtain ⟨c,ok⟩:=small X (by omega)
  obtain ⟨b,bb,bw⟩:=ring.outside s X xc c ok
  have wF (x : C) : w (F.symm x).val=x.val := by
    have q:=residue_rep pos (F.symm x) (Or.inl rfl)
    simp only [w,q,Equiv.apply_symm_apply]
  refine ⟨fun x=>if h : x∈C then F.symm ⟨x,h⟩ else b x,?_⟩
  intro x hx y hy e
  by_cases xx : x∈C <;> by_cases yy : y∈C
  · simp only [dif_pos xx,dif_pos yy]
    apply back
    change R (F (F.symm ⟨x,xx⟩)).val (F (F.symm ⟨y,yy⟩)).val
    simpa only [Equiv.apply_symm_apply] using e
  · simp only [dif_pos xx,dif_neg yy]
    have q:=bw y (mem_sdiff.mpr ⟨hy,yy⟩) (F.symm ⟨x,xx⟩) (by rw [wF]; exact s x y e)
    unfold Adj at q ⊢
    tauto
  · simp only [dif_neg xx,dif_pos yy]
    exact bw x (mem_sdiff.mpr ⟨hx,xx⟩) _ (by rw [wF];exact e)
  · simp only [dif_neg xx,dif_neg yy]
    exact bb x (mem_sdiff.mpr ⟨hx,xx⟩) y (mem_sdiff.mpr ⟨hy,yy⟩) e

theorem rainbow (s : ∀ i j,R i j → R j i) (ge : 3≤g) (odd : g%2=1)
    (U : Finset I) (sz : U.card+3≤2*g) (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z) :
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j := by
  classical
  by_cases fail : ∃ C : Finset I,C⊆U ∧ C.card≤g ∧ ¬Bicolour R C
  swap
  · exact ⟨fun _=>⟨0,by omega⟩,fun Z sub z b=>(fail ⟨Z,sub,z,b⟩).elim⟩
  obtain ⟨C,sub,z,b⟩:=fail
  have eq : C.card=g:=le_antisymm z (by by_contra! lt; exact b (small C lt))
  obtain ⟨key,ok⟩:=projection s ge odd U sz small C sub eq b
  refine ⟨key,?_⟩
  intro Z inc _ bad j
  by_contra! missing
  apply bad
  let col (x : I) : Fin 2:=⟨(if (key x).val<j.val then (key x).val+g else (key x).val)%2,by omega⟩
  refine ⟨col,?_⟩
  intro x hx y hy e same
  have l : (key x).val≠j.val:=fun h=>missing x hx (Fin.ext h)
  have r : (key y).val≠j.val:=fun h=>missing y hy (Fin.ext h)
  have q:=ok x (inc hx) y (inc hy) e
  have d:=congrArg Fin.val same
  simp only [col] at d
  unfold Adj at q
  split_ifs at d <;> omega

end LongReturns.OddProjection
/- Remove the explicit graph premise of section 55. -/
namespace LongReturns.Projected55
open Finset OddCycle Palette55 ChromaticFive
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem shortOdd : ShortOddCover := by
  intro g r ge odd size I dec R sym U uc small
  exact OddProjection.rainbow sym ge odd U (by omega) small

theorem boundary : Palette55.Boundary := boundaryOfCover shortOdd

theorem topHalf (M : DFA α Q) (hs : M.IsSynchronizing)
    (u : List α) (h : ℕ) (ge : 2*h+2≤Fintype.card Q)
    (size : (univ.image (fun q => M.evalFrom q u)).card≤2*h+2)
    (B : ℕ→ℕ) (price : ∀ i,3≤ i → i ≤ 2*h+2 → PairIn M i (B i)) :
    let p:=(h+1)/2
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1+(h-p)*(h+p+1)≤2*u.length+allFee B (2*h)+oddFee B p+
        (h-p)*(u.length+Fintype.card Q)+Fintype.card Q := by
  exact Palette55.topHalf shortOdd M hs u h ge size B price

theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing)
    (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+505≤47*b.length+36*u10.length+82*Fintype.card Q := by
  exact Palette55.elevenTwo M hs boundary ge b u10 rank r10

theorem eleven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length+865≤119*b.length+118*Fintype.card Q := by
  have p:=LowWord.Reuse.start M hs b 11 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=ChromaticFive.drop M 11 _ p _ rank
  have red : (univ.image (fun q => M.evalFrom q (b++u))).card≤10:=by
    simpa only [image_image,Function.comp_def,DFA.evalFrom_of_append] using ru
  obtain ⟨w,hw,wl⟩:=elevenTwo M hs ge b (b++u) rank red
  rw [List.length_append] at wl
  exact ⟨w,hw,by omega⟩

end LongReturns.Projected55


namespace LongReturns.Window54
open Finset
def cap (q n : ℕ) := if n<q then (q-1)^2-1 else (n-1)^2

theorem line (q n : ℕ) (lo : 2≤q) (ge : q≤n) :
    (q-1)^2+2*(q-1)*(n-q)≤cap q n := by
  rw [cap,if_neg (not_lt.mpr ge)]
  have e : n-1=q-1+(n-q) := by omega
  rw [e]
  nlinarith

end LongReturns.Window54

/- A common vertex gives one affine constraint in any rank.
Adapted from the short fiber collision argument of @neiam00. -/
namespace LongReturns.CommonCore
open Finset ChromaticFive

theorem breakCount {α Q : Type*} [Fintype Q] (m : ℕ) (hm : 0 < m) (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → ℚ) (e : Fin m → Q) (nz : ∀ q,f q≠0) :
    ∃ v : List α,v.length ≤ Fintype.card Q-1 ∧ (∑ i,f (M.evalFrom (e i) v))≠0 := by
  classical
  have hn : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  let Z : (Fin m → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin m, LinearMap.proj i
  have Z_apply (g : Fin m → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : Fin m, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let orbit (v : List α) := fun q => f (M.evalFrom q v)
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α), w.length ≤ k ∧ x = orbit w}
  have gen (w : List α) {k} (hw : w.length ≤ k) : orbit w ∈ V k :=
    Submodule.subset_span ⟨w, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, hl, rfl⟩
    exact ⟨w, hl.trans h, rfl⟩
  have dim0 : 1 ≤ Module.finrank ℚ (V 0) := by
    let x : V 0 := ⟨orbit [],gen [] le_rfl⟩
    have pos : x ≠ 0 := fun he => nz (e ⟨0,hm⟩) (congrFun (congrArg Subtype.val he) (e ⟨0,hm⟩))
    let _ : Nontrivial (V 0) := ⟨x,0,pos⟩
    exact Module.finrank_pos
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp [hm.ne'] at hzero
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  have escape : orbit r ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit,hz,hn,nz z] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r le_rfl))⟩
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
        rintro _ ⟨w, hl, rfl⟩
        exact gen (a :: w) (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) : orbit w ∈ V j := by
      induction w with
      | nil => exact gen [] (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r))
  have dim (j : ℕ) (hj : j ≤ d) : 1 + j ≤ Module.finrank ℚ (V j) := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q-1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α), w.length ≤ d ∧ orbit w ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hl, rfl⟩
    exact h w hl
  obtain ⟨w, hw, hbad⟩ := witness
  exact ⟨w,hw.trans dlen,fun h => hbad ((memH _).mpr h)⟩
end LongReturns.CommonCore
/- If every singleton and edge is missed by a maximum independent set,
Hall's inequality on any nonempty independent set has a spare vertex. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I]

def Miss (R : I→I→Prop) (k : ℕ) (U : Finset I) :=
  ∀ i∈U,∀ j∈U,R i j → ∃ Y : Finset I,Y⊆U ∧ Y.card=k ∧ Independent R Y ∧ i∉Y ∧ j∉Y

open scoped Classical in
noncomputable def extN (R : I→I→Prop) (U A : Finset I) :=
  U.filter (fun j => ∃ i∈A,i≠j ∧ R i j)

theorem edges (R : I→I→Prop) (U A : Finset I) (j : I) :
    j∈extN R U A ↔ j∈U ∧ ∃ i∈A,i≠j ∧ R i j := by
  classical
  simp [extN]

set_option maxHeartbeats 1000000 in
theorem strictHall (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (U : Finset I)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U)
    (A : Finset I) (sub : A⊆U) (ind : Independent R A) (pos : A.Nonempty) :
    A.card < (extN R U A).card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨i,hi⟩:=pos
    have iu:=sub hi
    obtain ⟨j,ju,ne,adj⟩ : ∃ j∈U,i≠j ∧ R i j := by
      by_contra! no
      obtain ⟨Z,zu,zc,zi,out,_⟩:=avoid i iu i iu (refl i)
      have mix : Independent R (insert i Z) := by
        intro a ha b hb h
        rcases mem_insert.mp ha with rfl|aZ <;> rcases mem_insert.mp hb with rfl|bZ
        · exact (h rfl).elim
        · exact no b (zu bZ) h
        · exact fun e => no a (zu aZ) h.symm (sym _ _ e)
        · exact zi a aZ b bZ h
      have big:=cap _ (insert_subset iu zu) mix
      rw [card_insert_of_notMem out,zc] at big
      omega
    obtain ⟨Y,yu,yc,yi,out,miss⟩:=avoid i iu j ju adj
    let N := extN R U
    have le : A∩Y⊂A := ssubset_of_subset_of_ne inter_subset_left (by
      intro eq; exact out (mem_inter.mp (show i∈A∩Y from by rw [eq];exact hi)).2)
    have mixed : Independent R (A∪(Y\N A)) := by
      intro x hx y hy h
      rcases mem_union.mp hx with ax|bx <;> rcases mem_union.mp hy with ay|by'
      · exact ind x ax y ay h
      · obtain ⟨t,m⟩:=mem_sdiff.mp by'
        exact fun xy => m ((edges _ _ _ _).mpr ⟨yu t,x,ax,h,xy⟩)
      · obtain ⟨t,m⟩:=mem_sdiff.mp bx
        exact fun xy => m ((edges _ _ _ _).mpr ⟨yu t,y,ay,h.symm,sym _ _ xy⟩)
      · exact yi x (mem_sdiff.mp bx).1 y (mem_sdiff.mp by').1 h
    have room:=cap _ (union_subset sub (sdiff_subset.trans yu)) mixed
    have inside : N (A∩Y)⊆N A\Y := by
      intro t ht
      obtain ⟨tu,x,hx,ne',ed⟩:=(edges _ _ _ _).mp ht
      obtain ⟨ax,yx⟩:=mem_inter.mp hx
      exact mem_sdiff.mpr ⟨(edges _ _ _ _).mpr ⟨tu,x,ax,ne',ed⟩,fun h => yi _ yx _ h ne' ed⟩
    have low : (A∩Y).card < (N A\Y).card := by
      by_cases e : (A∩Y).Nonempty
      · exact lt_of_lt_of_le (ih _ le (le.le.trans sub)
          (fun x hx y hy => ind x (le.le hx) y (le.le hy)) e) (card_le_card inside)
      rw [not_nonempty_iff_eq_empty.mp e,card_empty]
      exact card_pos.mpr ⟨j,mem_sdiff.mpr ⟨(edges _ _ _ _).mpr ⟨ju,i,hi,ne,adj⟩,miss⟩⟩
    have left:=card_union_add_card_inter A (Y\N A)
    have right:=card_le_card (show A∩(Y\N A) ⊆ A∩Y from
      fun t h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)
    have b1:=card_sdiff_add_card_inter Y (N A)
    have b2:=card_sdiff_add_card_inter (N A) Y
    rw [inter_comm Y] at b1
    change A.card < (N A).card
    omega

theorem matchAway [Fintype I] (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (U : Finset I) (x : I) (hx : x∈U)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) :
    ∃ A : Finset I,A⊆U.erase x ∧ A.card=k ∧ Independent R A ∧
      ∃ f : A→I,Function.Injective f ∧ ∀ i,f i∈U.erase x ∧ f i∉A ∧ R i.val (f i) := by
  classical
  obtain ⟨A,sub,ac,ai,miss,_⟩:=avoid x hx x hx (refl x)
  refine ⟨A,fun j hj => mem_erase.mpr ⟨fun e => miss (e ▸ hj),sub hj⟩,ac,ai,?_⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun i : A => fun j : I => j∈U.erase x ∧ j∉A ∧ R i.val j)).mp
  intro D
  by_cases small : D=∅
  · simp [small]
  let S:=D.image (fun i : A => i.val)
  have sa : S⊆A := by intro i hi;obtain ⟨j,_,rfl⟩:=mem_image.mp hi;exact j.property
  have eq : S.card=D.card:=card_image_of_injective _ Subtype.val_injective
  have lt:=strictHall R sym refl k U cap avoid S (sa.trans sub)
    (fun i hi j hj => ai i (sa hi) j (sa hj)) ((nonempty_iff_ne_empty.mpr small).image _)
  apply le_trans (b:=(extN R U S |>.erase x).card)
  · by_cases e : x∈extN R U S
    · rw [card_erase_of_mem e];omega
    · rw [erase_eq_of_notMem e];omega
  apply card_le_card
  intro j hj
  obtain ⟨ne,inN⟩:=mem_erase.mp hj
  obtain ⟨ju,i,hi,diff,rel⟩:=(edges _ _ _ _).mp inN
  obtain ⟨z,hz,rfl⟩:=mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,z,hz,mem_erase.mpr ⟨ne,ju⟩,fun h => ai _ z.property _ h diff rel,rel⟩

end LongReturns.Seven56

/- If every edge can be omitted by a maximum independent set, a vertex
left out of a near-perfect matching has at most two neighbours. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I]

private theorem vote (X Y Z : Finset I) (a b : I)
    (hX : a∈X ∨ b∈X) (hY : a∈Y ∨ b∈Y) (hZ : a∈Z ∨ b∈Z) :
    a∈(X∩Y)∪(Y∩Z)∪(Z∩X) ∨ b∈(X∩Y)∪(Y∩Z)∪(Z∩X) := by
  simp only [mem_union,mem_inter]
  tauto

set_option maxHeartbeats 2400000 in
theorem atMostTwo (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (k : ℕ) (U : Finset I) (x : I) (hx : x∈U) (uc : U.card=2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : ∀ y∈U,∀ z∈U,y≠z → R y z → ∃ X : Finset I,X⊆U ∧ X.card=k ∧ Independent R X ∧ y∉X ∧ z∉X)
    (A : Finset I) (sub : A⊆U.erase x) (ac : A.card=k)
    (f : A→I) (fi : Function.Injective f) (mate : ∀ i,f i∈U.erase x ∧ f i∉A ∧ R i.val (f i))
    (V : Finset I) (neigh : ∀ y∈V,y∈U.erase x ∧ R x y) : V.card≤2 := by
  classical
  have direct (i : A) : i.val≠f i := fun eq => (mate i).2.1 (eq ▸ i.property)
  have lhs (i : A) := mem_erase.mp (sub i.property)
  have rhs (i : A) := mem_erase.mp (mate i).1
  have base : (univ : Finset A).card=k:=by rw [card_univ,Fintype.card_coe,ac]
  have whole : A ∪ univ.image f=U.erase x := by
    have dis : Disjoint A (univ.image f):=by
      apply disjoint_left.mpr
      intro t h m
      obtain ⟨i,_,rfl⟩:=mem_image.mp m
      exact (mate i).2.1 h
    refine eq_of_subset_of_card_le (union_subset sub (image_subset_iff.mpr (fun i _ => (mate i).1))) ?_
    rw [card_union_of_disjoint dis,card_image_of_injective _ fi,card_erase_of_mem hx,ac,uc,base]
    omega
  let E (i : A) : Finset I:={i.val,f i}
  have pair (i : A) (t : I) : t∈E i ↔ t=i.val ∨ t=f i:=by simp [E]
  have distinct (i j : A) (t : I) (hi : t∈E i) (hj : t∈E j) : i=j:=by
    rcases (pair i t).mp hi with a|a <;> rcases (pair j t).mp hj with b|b
    · exact Subtype.ext (a.symm.trans b)
    · exact ((mate j).2.1 (by rw [←b,a];exact i.property)).elim
    · exact ((mate i).2.1 (by rw [←a,b];exact j.property)).elim
    · exact fi (a.symm.trans b)
  let hits (X : Finset I) : Finset A := univ.filter (fun i => i.val∈X ∨ f i∈X)
  have hit (X : Finset I) (i : A) : i∈hits X ↔ i.val∈X ∨ f i∈X:=by simp [hits]
  have count (X : Finset I) (xs : X⊆U) (one : ∀ i : A,i.val∈X → f i∉X) :
      (X.erase x).card≤(hits X).card:=by
    let pick (i : A) := if i.val∈X then i.val else f i
    have subp : X.erase x ⊆ (hits X).image pick := by
      intro y hy
      obtain ⟨ne,inside⟩:=mem_erase.mp hy
      have sy : y∈U.erase x:=mem_erase.mpr ⟨ne,xs inside⟩
      rw [←whole] at sy
      rcases mem_union.mp sy with a|b
      · exact mem_image.mpr ⟨⟨y,a⟩,(hit X _).mpr (.inl inside),by simp [pick,inside]⟩
      obtain ⟨i,_,rfl⟩:=mem_image.mp b
      have out : i.val∉X:=fun t => one i t inside
      exact mem_image.mpr ⟨i,(hit X i).mpr (.inr inside),by simp [pick,out]⟩
    exact (card_le_card subp).trans card_image_le
  have existsX (i : A) : ∃ X : Finset I,X⊆U ∧ Independent R X ∧ x∈X ∧
      ∀ j : A,j≠i → j.val∈X ∨ f j∈X:=by
    obtain ⟨X,xs,xc,ind,ai,bi⟩:=avoid i.val (lhs i).2 (f i) (rhs i).2 (direct i) (mate i).2.2
    have bound:=count X xs (fun j h t => ind _ (h) _ t (direct j) (mate j).2.2)
    have subh : hits X ⊆ univ.erase i:=by
      intro j hj
      exact mem_erase.mpr ⟨fun eq => ((hit X i).mp (eq ▸ hj)).elim ai bi,mem_univ _⟩
    have size:=card_le_card subh
    rw [card_erase_of_mem (mem_univ _),base] at size
    have pos : 0<k:=by rw [←ac];exact card_pos.mpr ⟨i.val,i.property⟩
    have yes : x∈X:=by
      by_contra no
      rw [erase_eq_of_notMem no] at bound
      omega
    rw [card_erase_of_mem yes] at bound
    have eq : hits X=univ.erase i:=eq_of_subset_of_card_le subh (by
      rw [card_erase_of_mem (mem_univ _),base];omega)
    exact ⟨X,xs,ind,yes,fun j ne => (hit X j).mp (by rw [eq];simp [ne])⟩
  choose X subX indX memX cover using existsX
  let W:=hits V
  have hp (i : A) (hi : i∈W) (j l : A) (ji : j≠i) (li : l≠i) :
      (i.val∈X j ∧ i.val∈X l) ∨ (f i∈X j ∧ f i∈X l) := by
    have a:=cover j i ji.symm
    have b:=cover l i li.symm
    rcases (hit V i).mp hi with p|p
    · have no (w : A) : i.val∉X w := fun h => indX w _ (memX w) _ h (lhs i).1.symm (neigh _ p).2
      exact .inr ⟨a.resolve_left (no j),b.resolve_left (no l)⟩
    · have no (w : A) : f i∉X w := fun h => indX w _ h _ (memX w) (rhs i).1 (sym _ _ (neigh _ p).2)
      exact .inl ⟨a.resolve_right (no j),b.resolve_right (no l)⟩
  have few : W.card≤2:=by
    by_contra! big
    obtain ⟨i,hi⟩:=card_pos.mp (show 0<W.card by omega)
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<(W.erase i).card by rw [card_erase_of_mem hi];omega)
    obtain ⟨l,hl⟩:=card_pos.mp (show 0<((W.erase i).erase j).card by
      rw [card_erase_of_mem hj,card_erase_of_mem hi];omega)
    obtain ⟨ji,mj⟩:=mem_erase.mp hj
    obtain ⟨lj,ll⟩:=mem_erase.mp hl
    obtain ⟨li,ml⟩:=mem_erase.mp ll
    let D := (X i∩X j)∪(X j∩X l)∪(X l∩X i)
    have shape (t : I) : t∈D ↔ (t∈X i ∧ t∈X j) ∨ (t∈X j ∧ t∈X l) ∨ (t∈X l ∧ t∈X i):=by
      simp [D]
    have ds : D⊆U:=by
      intro t ht
      rcases (shape t).mp ht with h|h|h
      · exact subX i h.1
      · exact subX j h.1
      · exact subX l h.1
    have di : Independent R D:=by
      intro a ha b hb ne
      have m:= (shape a).mp ha
      have n:= (shape b).mp hb
      have yes : (a∈X i ∧ b∈X i) ∨ (a∈X j ∧ b∈X j) ∨ (a∈X l ∧ b∈X l):=by tauto
      rcases yes with h|h|h
      · exact indX i _ h.1 _ h.2 ne
      · exact indX j _ h.1 _ h.2 ne
      · exact indX l _ h.1 _ h.2 ne
    have full (r : A) : ∃ z∈E r,z∈D:=by
      suffices r.val∈D ∨ f r∈D from
        this.elim (fun h => ⟨_,(pair r _).mpr (.inl rfl),h⟩) (fun h => ⟨_,(pair r _).mpr (.inr rfl),h⟩)
      by_cases a : r=i
      · subst r
        exact (hp i hi j l ji li).imp (fun h => (shape _).mpr (.inr (.inl h))) (fun h => (shape _).mpr (.inr (.inl h)))
      by_cases b : r=j
      · subst r
        exact (hp j mj l i lj ji.symm).imp (fun h => (shape _).mpr (.inr (.inr h))) (fun h => (shape _).mpr (.inr (.inr h)))
      by_cases c : r=l
      · subst r
        exact (hp l ml i j li.symm lj.symm).imp (fun h => (shape _).mpr (.inl h)) (fun h => (shape _).mpr (.inl h))
      exact vote _ _ _ _ _ (cover i r a) (cover j r b) (cover l r c)
    choose g hg gd using full
    have gi : Function.Injective g := by
      intro m n he
      exact distinct m n _ (hg m) (by rw [he];exact hg n)
    have nx (m : A) : g m≠x := by
      rcases (pair _ _).mp (hg m) with h|h
      · rw [h];exact (lhs m).1
      · rw [h];exact (rhs m).1
    have inside : univ.image g ⊆ D.erase x := image_subset_iff.mpr (fun m _ => mem_erase.mpr ⟨nx m,gd m⟩)
    have xx : x∈D := (shape _).mpr (.inl ⟨memX i,memX j⟩)
    have gt:=card_le_card inside
    rw [card_image_of_injective _ gi,base,card_erase_of_mem xx] at gt
    have sm:=cap D ds di
    have pos:=card_pos.mpr (show D.Nonempty from ⟨x,xx⟩)
    omega
  have su : V⊆U.erase x:=fun y h => (neigh y h).1
  by_cases kle : k≤1
  · have c:=card_le_card su
    rw [card_erase_of_mem hx] at c
    omega
  have no (i : A) (p : i.val∈V) (q : f i∈V) : False := by
    obtain ⟨j,hj⟩:=card_pos.mp (show 0<((univ : Finset A).erase i).card by
      rw [card_erase_of_mem (mem_univ _),base];omega)
    have nz:=(mem_erase.mp hj).1
    rcases cover j i nz.symm with h|h
    · exact indX j _ (memX j) _ h (lhs i).1.symm (neigh _ p).2
    · exact indX j _ (memX j) _ h (rhs i).1.symm (neigh _ q).2
  have bound:=count V (su.trans (erase_subset _ _)) no
  rw [erase_eq_of_notMem (show x∉V from fun h => notMem_erase x U (su h))] at bound
  exact bound.trans few

end LongReturns.Seven56

/- The exceptional obstruction only needs regularity and distinct
closed neighbourhoods on seven vertices. -/
namespace LongReturns.Seven56
open Finset

variable {I : Type}

open scoped Classical in
noncomputable def nbr (R : I→I→Prop) (X : Finset I) (i : I) : Finset I :=
  X.filter (fun t => R i t)

def Bad (R : I→I→Prop) (X : Finset I) : Prop :=
  X.card=7 ∧ (∀ i∈X,(nbr R X i).card=3) ∧
  (∀ i∈X,∀ j∈X,i≠j → ∃ t∈X, t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t))

end LongReturns.Seven56

/- The only graphs on at most 2k+1 labels without a point or edge
meeting all maximum k-sets have exactly 2k+1 vertices and degree two. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I] [Fintype I]

theorem regular (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 2≤k) (U : Finset I) (pos : U.Nonempty) (small : U.card≤2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) :
    U.card=2*k+1 ∧ ∀ x∈U,(nbr R U x).card=3 := by
  classical
  obtain ⟨i,iu⟩:=pos
  obtain ⟨D,du,dc,di,_,_⟩:=avoid i iu i iu (refl i)
  have large:=strictHall R sym refl k U cap avoid D du di (card_pos.mp (by omega))
  have upper : extN R U D⊆U\D := by
    intro j hj
    obtain ⟨ju,t,td,ne,ed⟩:=(edges _ _ _ _).mp hj
    exact mem_sdiff.mpr ⟨ju,fun jd => di t td j jd ne ed⟩
  have up:=card_le_card upper
  rw [card_sdiff_of_subset du] at up
  have uc : U.card=2*k+1:=by omega
  refine ⟨uc,?_⟩
  intro x hx
  obtain ⟨A,sub,ac,_,f,fi,mate⟩:=matchAway R sym refl k U x hx cap avoid
  have outside : (nbr R U x).erase x=extN R U {x} := by
    ext j
    simp only [nbr,mem_erase,mem_filter,edges,mem_singleton,exists_eq_left]
    rw [ne_comm (a:=x) (b:=j)]
    tauto
  have h:=strictHall R sym refl k U cap avoid {x} (singleton_subset_iff.mpr hx)
    (by simp [Independent]) (singleton_nonempty _)
  have b:=atMostTwo R sym k U x hx uc cap (fun y hy z hz _ => avoid y hy z hz)
    A sub ac f fi mate ((nbr R U x).erase x) (by
      intro y hy
      obtain ⟨ne,m⟩:=mem_erase.mp hy
      obtain ⟨yu,ed⟩:=mem_filter.mp m
      exact ⟨mem_erase.mpr ⟨ne,yu⟩,ed⟩)
  have n : x∈nbr R U x:=by simp [nbr,hx,refl]
  rw [card_singleton,← outside,card_erase_of_mem n] at h
  rw [card_erase_of_mem n] at b
  omega
end LongReturns.Seven56

/- Strict Hall excludes two vertices with equal neighbours off that pair.
The adjacent case splits off a saturated triangle, and the nonadjacent
case contradicts strictness on the pair itself. -/
namespace LongReturns.Seven56
open Finset CommonCore

set_option maxHeartbeats 1800000 in
theorem noTwins {I : Type} [DecidableEq I] [Fintype I] (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (refl : ∀ i,R i i) (k : ℕ) (lo : 2≤k) (U : Finset I) (uc : U.card=2*k+1)
    (cap : ∀ X : Finset I,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) (deg : ∀ x∈U,(nbr R U x).card=3) :
    ∀ i∈U,∀ j∈U,i≠j → ∃ t∈U,t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t) := by
  classical
  intro i hi j hj ne
  by_contra! twins
  have eq (t : I) (ht : t∈U) (ti : t≠i) (tj : t≠j) : R i t ↔ R j t := twins t ht ti tj
  have nn (a b : I) : b∈nbr R U a ↔ b∈U ∧ R a b:=by simp [nbr]
  have dc:=deg i hi
  have ec : ({i,j} : Finset I).card=2:=card_pair ne
  by_cases link : R i j
  swap
  · have ind : Independent R {i,j}:=by
      intro a ha b hb d h
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · exact d rfl
      · exact link h
      · exact link (sym _ _ h)
      · exact d rfl
    have lt:=strictHall R sym refl k U cap avoid {i,j} (by simp [insert_subset_iff,hi,hj]) ind (by simp)
    have sub : extN R U {i,j} ⊆ (nbr R U i).erase i := by
      intro t ht
      obtain ⟨tu,y,hy,d,h⟩:=(edges _ _ _ _).mp ht
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_erase.mpr ⟨d.symm,(nn _ _).mpr ⟨tu,h⟩⟩
      have ti : t≠i:=by
        intro same
        subst t
        exact link (sym _ _ h)
      exact mem_erase.mpr ⟨ti,(nn _ _).mpr ⟨tu,(eq _ tu ti d.symm).mpr h⟩⟩
    have bound:=card_le_card sub
    rw [card_erase_of_mem ((nn i i).mpr ⟨hi,refl i⟩),dc] at bound
    omega
  obtain ⟨z,hz,out⟩:=not_subset.mp (show ¬nbr R U i⊆{i,j} from fun h => by
    have c:=card_le_card h
    omega)
  obtain ⟨zu,iz⟩:=(nn _ _).mp hz
  simp only [mem_insert,mem_singleton,not_or] at out
  have jz:=(eq _ zu out.1 out.2).mp iz
  let T : Finset I:={z,i,j}
  have ts : T⊆U:=by simp [T,insert_subset_iff,zu,hi,hj]
  have tc : T.card=3:=by
    rw [show T=insert z {i,j} from rfl,card_insert_of_notMem (by simpa using out),ec]
  have full (a : I) (ha : a∈T) : nbr R U a=T := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [tc,deg a (ts ha)])
    intro b hb
    refine (nn _ _).mpr ⟨ts hb,?_⟩
    simp only [T,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl
    · exact refl _
    · exact sym _ _ iz
    · exact sym _ _ jz
    · exact iz
    · exact refl _
    · exact link
    · exact jz
    · exact sym _ _ link
    · exact refl _
  obtain ⟨Y,ys,yc,yi,mi,mj⟩:=avoid i hi j hj link
  let Z:=Y\T
  have ze : k≤Z.card+1:=by
    have sub : Y∩T⊆{z}:=by
      intro b hb
      obtain ⟨hy,ht⟩:=mem_inter.mp hb
      simp only [T,mem_insert,mem_singleton] at ht
      rcases ht with h|rfl|rfl
      · exact mem_singleton.mpr h
      · exact (mi hy).elim
      · exact (mj hy).elim
    have bound:=card_le_card sub
    rw [card_singleton] at bound
    have size:=card_sdiff_add_card_inter Y T
    change k≤(Y\T).card+1
    omega
  have zz : Z⊆Y:=sdiff_subset
  have zs:=zz.trans ys
  have zi : Independent R Z:=fun a ha b hb d => yi _ (zz ha) _ (zz hb) d
  have lt:=strictHall R sym refl k U cap avoid Z zs zi (card_pos.mp (by omega))
  have outside : extN R U Z ⊆ U\(T∪Z):=by
    intro b hb
    obtain ⟨bu,a,ha,d,ab⟩:=(edges _ _ _ _).mp hb
    refine mem_sdiff.mpr ⟨bu,?_⟩
    intro inside
    rcases mem_union.mp inside with bt|bz
    · have h : a∈nbr R U b := (nn _ _).mpr ⟨zs ha,sym _ _ ab⟩
      rw [full b bt] at h
      exact (mem_sdiff.mp ha).2 h
    exact zi a ha b bz d ab
  have bound:=card_le_card outside
  have sep : Disjoint T Z:=disjoint_left.mpr (fun _ t z => (mem_sdiff.mp z).2 t)
  rw [card_sdiff_of_subset (union_subset ts zs),card_union_of_disjoint sep,tc,uc] at bound
  omega

end LongReturns.Seven56

/- For regular induced subgraphs obtained by deleting two vertices,
a single exchange prevents the exchanged vertices from coexisting in
any twin-free copy of the same degree. The relation includes loops. -/
namespace LongReturns.Seven56
open Finset
variable {I : Type} [DecidableEq I]

def Shape (R : I→I→Prop) (k d : ℕ) (X : Finset I) : Prop :=
  X.card=k ∧ (∀ i∈X,(nbr R X i).card=d) ∧
  (∀ i∈X,∀ j∈X,i≠j → ∃ t∈X,t≠i ∧ t≠j ∧ ¬(R i t ↔ R j t))

theorem sameCount (R : I→I→Prop) (U : Finset I)
    (x y i : I) (hx : x∈U) (hy : y∈U)
    (d : ℕ) (a : (nbr R (U.erase x) i).card=d) (b : (nbr R (U.erase y) i).card=d) :
    R i x ↔ R i y := by
  classical
  have erase (t : I) : nbr R (U.erase t) i=(nbr R U i).erase t := by
    ext v
    simp only [nbr,mem_filter,mem_erase]
    tauto
  have count (t : I) (ht : t∈U) (eq : (nbr R (U.erase t) i).card=d) :
      R i t ↔ (nbr R U i).card=d+1 := by
    rw [erase] at eq
    by_cases yes : R i t
    · have inN : t∈nbr R U i := by simp [nbr,ht,yes]
      have pos := card_pos.mpr (show (nbr R U i).Nonempty from ⟨t,inN⟩)
      rw [card_erase_of_mem inN] at eq
      exact iff_of_true yes (by omega)
    · rw [erase_eq_of_notMem (show t∉nbr R U i by simp [nbr,yes])] at eq
      exact iff_of_false yes (by omega)
  exact (count x hx a).trans (count y hy b).symm

theorem oneDiff (A B : Finset I) (a : I) (sz : A.card=B.card)
    (same : ∀ i,i≠a → (i∈A ↔ i∈B)) : A=B := by
  by_cases h : a∈A
  · exact (eq_of_subset_of_card_le (show B⊆A from fun i hi =>
      if e : i=a then e.symm ▸ h else (same i e).mpr hi) sz.le).symm
  · exact eq_of_subset_of_card_le (show A⊆B from fun i hi =>
      (same i (fun e => h (e ▸ hi))).mp hi) sz.ge

theorem incompatible (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k d : ℕ) (U : Finset I) (a x y : I) (hx : x∈U.erase a) (hy : y∈U.erase a)
    (ne : x≠y) (left : Shape R k d ((U.erase a).erase x))
    (right : Shape R k d ((U.erase a).erase y))
    (Z : Finset I) (sub : Z⊆U) (bad : Shape R k d Z) (xz : x∈Z) (yz : y∈Z) : False := by
  classical
  have f (i j : I) : R i j ↔ R j i := ⟨sym i j,sym j i⟩
  let N (i : I) := (nbr R Z i).erase i
  have nc (i : I) (hi : i∈Z) : (N i).card=d-1 := by
    unfold N
    rw [card_erase_of_mem (show i∈nbr R Z i by simp [nbr,hi,refl]),bad.2.1 i hi]
  have outside (t : I) (hz : t∈Z) (ha : t≠a) (tx : t≠x) (ty : t≠y) : R x t ↔ R y t := by
    have h : t∈U.erase a:=mem_erase.mpr ⟨ha,sub hz⟩
    exact (f x t).trans ((sameCount R (U.erase a) x y t hx hy d
      (left.2.1 t (mem_erase.mpr ⟨tx,h⟩)) (right.2.1 t (mem_erase.mpr ⟨ty,h⟩))).trans (f t y))
  have equal : nbr R Z x=nbr R Z y ∨ N x=N y := by
    by_cases adj : R x y
    · left
      apply oneDiff _ _ a ((bad.2.1 x xz).trans (bad.2.1 y yz).symm)
      intro t ha
      rcases eq_or_ne t x with rfl|tx
      · simp [nbr,xz,refl,sym _ _ adj]
      rcases eq_or_ne t y with rfl|ty
      · simp [nbr,yz,refl,adj]
      by_cases tz : t∈Z
      · simp only [nbr,mem_filter,tz,true_and,outside t tz ha tx ty]
      · simp [nbr,tz]
    · right
      apply oneDiff _ _ a ((nc x xz).trans (nc y yz).symm)
      intro t ha
      rcases eq_or_ne t x with rfl|tx
      · simp [N,nbr,(f y t).not.mpr adj]
      rcases eq_or_ne t y with rfl|ty
      · simp [N,nbr,adj]
      by_cases tz : t∈Z
      · simp only [N,nbr,mem_erase,mem_filter,tz,and_iff_right tx,and_iff_right ty,true_and,outside t tz ha tx ty]
      · simp [N,nbr,tz]
  obtain ⟨t,hz,tx,ty,fail⟩:=bad.2.2 x xz y yz ne
  apply fail
  rcases equal with eq|eq
  · simpa only [nbr,mem_filter,hz,true_and] using (show t∈nbr R Z x ↔ t∈nbr R Z y by rw [eq])
  · simpa only [N,mem_erase,nbr,mem_filter,hz,and_iff_right tx,and_iff_right ty,true_and] using (show t∈N x ↔ t∈N y by rw [eq])

end LongReturns.Seven56

/- Inside an odd-sized ambient set a family of twin-free regular
copies obtained by deleting two points has a transversal of size at most
three, intersecting each copy exactly once. -/
namespace LongReturns.Seven56
open Finset
variable {I : Type} [DecidableEq I]

theorem eraseTwo (U X : Finset I) (a x : I)
    (sub : X⊆U) (size : U.card=X.card+2) (aU : a∈U) (xU : x∈U)
    (na : a∉X) (nx : x∉X) (ne : a≠x) : (U.erase a).erase x=X := by
  symm
  apply eq_of_subset_of_card_le
  · intro t h
    exact mem_erase.mpr ⟨fun e => nx (e ▸ h),mem_erase.mpr ⟨fun e => na (e ▸ h),sub h⟩⟩
  · rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,xU⟩),card_erase_of_mem aU]
    omega

theorem missingSwap (U : Finset I) (P : Finset I→Prop) (k : ℕ)
    (odd : k%2=1) (uc : U.card=k+2)
    (sz : ∀ X,P X → X.card=k)
    (missing : ∀ a∈U,∃ X : Finset I,X⊆U ∧ P X ∧ a∉X) :
    ∃ a∈U,∃ x∈U.erase a,∃ y∈U.erase a,
      x≠y ∧ P ((U.erase a).erase x) ∧ P ((U.erase a).erase y) := by
  classical
  let F := (U.powersetCard 2).filter (fun E => P (U\E))
  have good (E : Finset I) (h : E∈F) : E⊆U ∧ E.card=2 ∧ P (U\E) := by
    simpa only [F,mem_filter,mem_powersetCard,and_assoc] using h
  have cover : F.biUnion id=U := by
    ext a
    constructor
    · intro h
      obtain ⟨E,hE,ha⟩:=mem_biUnion.mp h
      exact (good E hE).1 ha
    · intro ha
      obtain ⟨X,s,p,out⟩:=missing a ha
      have eq : U\(U\X)=X:=by
        ext i
        simp only [mem_sdiff]
        exact ⟨fun ⟨h,t⟩ => by by_contra n;exact t ⟨h,n⟩,fun h => ⟨s h,fun t => t.2 h⟩⟩
      apply mem_biUnion.mpr
      exact ⟨U\X,mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨sdiff_subset,by rw [card_sdiff_of_subset s,uc,sz X p];omega⟩,by rwa [eq]⟩,
        mem_sdiff.mpr ⟨ha,out⟩⟩
  have other (a : I) (E : Finset I) (e : E∈F) (ha : a∈E) :
      ∃ x∈U.erase a,E={a,x} ∧ P ((U.erase a).erase x) := by
    obtain ⟨s,count,prop⟩:=good E e
    have pos : (E.erase a).Nonempty:=card_pos.mp (by rw [card_erase_of_mem ha,count];decide)
    obtain ⟨x,hx⟩:=pos
    obtain ⟨ne,xe⟩:=mem_erase.mp hx
    have eq : E={a,x} := (eq_of_subset_of_card_le
      (show ({a,x}:Finset I)⊆E from insert_subset ha (singleton_subset_iff.mpr xe)) (by rw [count,card_pair ne.symm])).symm
    refine ⟨x,mem_erase.mpr ⟨ne,s xe⟩,eq,?_⟩
    have er : (U.erase a).erase x=U\E := by
      ext i
      simp only [eq,mem_sdiff,mem_insert,mem_singleton,mem_erase]
      tauto
    rwa [er]
  by_contra fail
  have dis : (F : Set (Finset I)).PairwiseDisjoint id := by
    intro E e D h ne
    apply disjoint_left.mpr
    intro a ha da
    obtain ⟨x,hx,xe,px⟩:=other a E e ha
    obtain ⟨y,hy,yd,py⟩:=other a D h da
    exact fail ⟨a,(good _ e).1 ha,x,hx,y,hy,fun eq => ne (by rw [xe,yd,eq]),px,py⟩
  have eq : U.card=F.card*2 := by
    rw [←cover,card_biUnion dis]
    calc
      _ = ∑ _∈F, (2:ℕ) := sum_congr rfl (fun E h => (good E h).2.1)
      _ = _ := by simp
  omega

theorem transversal (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k d : ℕ) (odd : k%2=1) (U : Finset I) (size : U.card=k+2) :
    ∃ V : Finset I, ∀ X : Finset I,X⊆U → Shape R k d X → (X∩V).card=1 := by
  by_cases miss : ∀ a∈U,∃ X : Finset I,X⊆U ∧ Shape R k d X ∧ a∉X
  swap
  · push Not at miss
    obtain ⟨a,_,yes⟩:=miss
    exact ⟨{a},fun X s h => by rw [inter_singleton_of_mem (yes _ s h),card_singleton]⟩
  obtain ⟨a,au,x,xh,y,yh,ne,left,right⟩:=
    missingSwap U (Shape R k d) k odd size (fun X h => h.1) miss
  have first:=incompatible R sym refl k d U a x y xh yh ne left right
  by_cases closed : Shape R k d ((U.erase x).erase y)
  swap
  · refine ⟨{x,y},?_⟩
    intro X s h
    by_cases hx : x∈X
    · have out:=first X s h hx
      have eq : X∩{x,y}={x} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
      rw [eq,card_singleton]
    · have present : y∈X := by
        by_contra out
        apply closed
        rw [eraseTwo U X x y s (by rw [h.1,size]) (mem_erase.mp xh).2 (mem_erase.mp yh).2 hx out ne]
        exact h
      have eq : X∩{x,y}={y} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
      rw [eq,card_singleton]
  obtain ⟨xa,xu⟩:=mem_erase.mp xh
  obtain ⟨ya,yu⟩:=mem_erase.mp yh
  have second:=incompatible R sym refl k d U x a y (mem_erase.mpr ⟨xa.symm,au⟩)
    (mem_erase.mpr ⟨ne.symm,yu⟩) ya.symm (by rwa [erase_right_comm]) closed
  have third:=incompatible R sym refl k d U y a x (mem_erase.mpr ⟨ya.symm,au⟩)
    (mem_erase.mpr ⟨ne,xu⟩) xa.symm (by rwa [erase_right_comm]) (by rwa [erase_right_comm])
  refine ⟨{a,x,y},?_⟩
  intro X s h
  have one:=first X s h
  have two:=second X s h
  have three:=third X s h
  have any : a∈X ∨ x∈X ∨ y∈X := by
    by_contra! out
    have eq:=eraseTwo U X a x s (by rw [h.1,size]) au xu out.1 out.2.1 xa.symm
    exact out.2.2 (eq ▸ mem_erase.mpr ⟨ne.symm,yh⟩)
  rcases any with ha|hx|hy
  · have eq : X∩{a,x,y}={a} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]
  · have eq : X∩{a,x,y}={x} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]
  · have eq : X∩{a,x,y}={y} := by ext t;simp only [mem_inter,mem_insert,mem_singleton];grind
    rw [eq,card_singleton]

end LongReturns.Seven56

/- After a word of odd rank k, resolve the regular obstruction by a
word of rank at most k+2 and at most n-1 additional letters. -/
namespace LongReturns.Seven56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem selectShape (M : DFA α Q) (hs : M.IsSynchronizing)
    (k d : ℕ) (lo : 3≤k) (odd : k%2=1) (ge : k+2≤Fintype.card Q)
    (u b : List α) (ru : (univ.image (fun q => M.evalFrom q u)).card≤k)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤k+2)
    (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) :
    ∃ w : List α,w.length≤u.length+b.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤k ∧
      ¬Shape R k d (univ.image (fun q => M.evalFrom q w)) := by
  classical
  let Y:=univ.image (fun q => M.evalFrom q u)
  by_cases eq : Y.card=k
  swap
  · exact ⟨u,by omega,ru,fun bad => eq bad.1⟩
  obtain ⟨U,sub,_,uc⟩:=exists_subsuperset_card_eq
    (subset_univ (univ.image (fun q => M.evalFrom q b))) rb (by simpa using ge)
  obtain ⟨V,ok⟩:=transversal R sym refl k d odd U uc
  let f (z : Q) : ℚ:=(if z∈V then (k:ℚ) else 0)-1
  have nz (z : Q) : f z≠0 := by
    have big : (3:ℚ)≤k := by exact_mod_cast lo
    unfold f
    split <;> linarith
  let idx : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,fail⟩:=CommonCore.breakCount k (by omega) M hs
    (fun z => f (M.evalFrom z b)) (fun i => (idx i).val) (fun z => nz _)
  let g (i : Fin k) := M.evalFrom (M.evalFrom (idx i).val v) b
  let Z := univ.image g
  have image : (univ.image (fun q => M.evalFrom q (u++v++b)))=Z := by
    ext z
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩:=mem_image.mp h
      let y : Y := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
      refine mem_image.mpr ⟨idx.symm y,mem_univ _,?_⟩
      simp [g,y,DFA.evalFrom_of_append]
    · intro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      obtain ⟨q,_,hq⟩:=mem_image.mp (idx i).property
      refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      simp [g,DFA.evalFrom_of_append,hq]
  have small : Z.card≤k:=card_image_le.trans (by simp)
  refine ⟨u++v++b,by simp only [List.length_append];omega,by rw [image];exact small,?_⟩
  rw [image]
  intro bad
  have inside : Z⊆U := by
    intro z h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact sub (mem_image_of_mem _ (mem_univ _))
  have one:=ok Z inside bad
  have inj : Set.InjOn g (univ : Finset (Fin k)) :=
    injOn_of_card_image_eq (by change Z.card=_;rw [bad.1];simp)
  apply fail
  change (∑ i, f (g i))=0
  rw [←sum_image inj]
  change (∑ z∈Z, f z)=0
  have same : Z.filter (fun z => z∈V)=Z∩V := by ext z;simp
  simp only [f,sum_sub_distrib,←sum_filter,same,sum_const,one,bad.1,nsmul_eq_mul]
  ring

theorem selectNine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (u7 u9 : List α) (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) :
    ∃ w : List α,w.length≤u7.length+u9.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤7 ∧
      ¬Bad R (univ.image (fun q => M.evalFrom q w)) :=
  selectShape M hs 7 3 (by decide) (by decide) ge u7 u9 r7 r9 R sym refl

end LongReturns.Seven56

/- A transversal consisting of a single label or a cheap pair.
There is one nonzero count test, including at transient states. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

omit [Fintype Q] [DecidableEq Q] in
theorem upper (M : DFA α Q) (k B : ℕ) (price : PairIn M (k+1) B)
    (X : Finset Q) (h : Independent (Cheap M B) X) : X.card≤k := by
  by_contra! big
  obtain ⟨Y,sy,yc⟩:=exists_subset_card_eq (show k+1≤X.card by omega)
  let idx : Fin (k+1) ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,yc])).symm
  obtain ⟨i,j,ne,e⟩:=price (fun i => (idx i).val)
    (fun _ _ eq => idx.injective (Subtype.ext eq))
  exact h _ (sy (idx i).property) _ (sy (idx j).property)
    (fun eq => ne (idx.injective (Subtype.ext eq))) e

theorem testEdge (M : DFA α Q) (hs : M.IsSynchronizing)
    (k B : ℕ) (lo : 2≤k) (b : List α)
    (hit : ¬Miss (Cheap M B) k (univ.image (fun q => M.evalFrom q b))) :
    PairIn M k (B+b.length+(Fintype.card Q-1)) := by
  classical
  unfold Miss at hit
  push Not at hit
  obtain ⟨x,_,y,_,xy,meet⟩:=hit
  let H (p : Q) := p=x ∨ p=y
  have same (p q : Q) (hp : H p) (hq : H q) : Cheap M B p q := by
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact Cheap.refl _ _ _
    · exact xy
    · exact xy.symm
    · exact Cheap.refl _ _ _
  let f (q : Q) : ℚ := (if H (M.evalFrom q b) then (k:ℚ) else 0)-1
  have nz (q : Q) : f q≠0 := by
    have h : (2:ℚ)≤k := by exact_mod_cast lo
    unfold f
    split <;> linarith
  intro t _
  obtain ⟨w,wl,bad⟩:=breakCount k (by omega) M hs f t nz
  let g (i : Fin k) := M.evalFrom (M.evalFrom (t i) w) b
  by_contra fail
  have hard (i j : Fin k) (ne : i≠j) : ¬Cheap M B (g i) (g j) := by
    rintro ⟨z,zl,eq⟩
    apply fail
    refine ⟨i,j,ne,w++b++z,by simp only [List.length_append];omega,?_⟩
    simp only [DFA.evalFrom_of_append]
    exact eq
  have inj : Function.Injective g := by
    intro i j h
    by_contra ne
    exact hard i j ne (by rw [h];exact Cheap.refl _ _ _)
  let X:=univ.image g
  have sub : X⊆univ.image (fun q => M.evalFrom q b) := by
    intro z hz
    obtain ⟨i,_,rfl⟩:=mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ _)
  have xc : X.card=k:=by simp [X,card_image_of_injective _ inj]
  have ind : Independent (Cheap M B) X := by
    intro r hr s hs' h
    obtain ⟨i,_,rfl⟩:=mem_image.mp hr
    obtain ⟨j,_,rfl⟩:=mem_image.mp hs'
    exact hard i j (fun e => h (congrArg g e))
  obtain ⟨i,hi⟩ : ∃ i,H (g i) := by
    by_contra! nothit
    have nx : x∉X:=by
      intro h
      obtain ⟨i,_,eq⟩:=mem_image.mp h
      exact nothit i (.inl eq)
    obtain ⟨j,_,eq⟩:=mem_image.mp (meet X sub xc ind nx)
    exact nothit j (.inr eq)
  have form (j : Fin k) : f (M.evalFrom (t j) w) = (if j=i then (k:ℚ) else 0)-1 := by
    change (if H (g j) then (k:ℚ) else 0)-1=_
    have h : H (g j) ↔ j=i := by
      refine ⟨fun yes => ?_,fun e => e.symm ▸ hi⟩
      by_contra ne
      exact hard j i ne (same _ _ yes hi)
    simp only [h]
  apply bad
  simp [form,Finset.sum_sub_distrib]

end LongReturns.Seven56

/- Project onto at most 2k+1 labels and remove the exceptional
regular graph using a second, independent projection onto at most 2k+3. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem exceptional (R : Q→Q→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 2≤k) (U : Finset Q) (pos : U.Nonempty) (small : U.card≤2*k+1)
    (cap : ∀ X : Finset Q,X⊆U → Independent R X → X.card≤k)
    (avoid : Miss R k U) : Shape R (2*k+1) 3 U := by
  obtain ⟨uc,deg⟩:=regular R sym refl k lo U pos small cap avoid
  exact ⟨uc,deg,noTwins R sym refl k lo U uc cap avoid deg⟩

theorem twoWords (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 2≤k) (ge : 2*k+3≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+3)
    (B : ℕ) (price : PairIn M (k+1) B) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  let R := Cheap M B
  have sym (i j : Q) (h : R i j) : R j i:=h.symm
  have refl (i : Q) : R i i:=Cheap.refl _ _ _
  obtain ⟨w,wl,small,good⟩:=selectShape M hs (2*k+1) 3 (by omega) (by omega) ge
    u b ru rb R sym refl
  have pos : (univ.image (fun q => M.evalFrom q w)).Nonempty:=
    ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  have hit : ¬Miss R k (univ.image (fun q => M.evalFrom q w)) :=
    fun avoid => good (exceptional R sym refl k lo _ pos small
      (fun X _ => upper M k B price X) avoid)
  exact SplitWindow.relax (testEdge M hs k B lo w hit) (by omega)

end LongReturns.Seven56

/- A weighted test on 2k+4 labels. Each exceptional image has
three omitted labels. If every closed degree is five or six, the
omitted labels form an independent set by counting the cut edges. -/
namespace LongReturns.Seven56
open Finset CommonCore
variable {I : Type} [DecidableEq I] [Fintype I]

omit [Fintype I] in
private theorem countWeight (R : I → I → Prop) (x : I) (k c t : ℕ)
    (_lo : 3≤k) (ct : 1≤c) (cm : c<2*k+1)
    (U : Finset I)
    (num : ∀ X : Finset I,X⊆U → X.card=2*k+1 → Miss R k X →
      (nbr R X x).card+(if x∈X then t else 0)=c) :
    ∃ f : I→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset I,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0 := by
  classical
  let m:=2*k+1
  let f (z : I) : ℚ:=((if R x z then (m:ℚ) else 0)+(if z=x then (t:ℚ)*m else 0))-c
  have big : (c:ℚ) < m := by exact_mod_cast cm
  have pos : 1≤(c:ℚ) := by exact_mod_cast ct
  have pos' : 0≤(t:ℚ)*m := by positivity
  refine ⟨f,?_,?_⟩
  · intro z
    unfold f
    by_cases eq : z=x
    · subst z
      rw [if_pos rfl]
      by_cases r : R x x
      · rw [if_pos r];linarith
      rw [if_neg r]
      by_cases t0 : t=0
      · rw [t0];simp;linarith
      have tp : 1≤(t:ℚ) := by exact_mod_cast (show 1≤t by omega)
      nlinarith
    rw [if_neg eq]
    split <;> linarith
  intro X sub xc miss
  have formula:=num X sub xc miss
  have eq : ((nbr R X x).card:ℚ)+(if x∈X then (t:ℚ) else 0)=c := by
    split <;> split at formula <;> first | contradiction | exact_mod_cast formula
  have sc : X.card=m:=xc
  simp only [f,sum_sub_distrib,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,sc]
  change ((nbr R X x).card:ℚ)*m+((X.filter (fun z => z=x)).card:ℚ)*((t:ℚ)*m)-(m:ℚ)*c=0
  rw [←eq]
  by_cases hit : x∈X
  · rw [if_pos hit,show (X.filter (fun z => z=x))={x} by ext z;simp;grind,card_singleton]
    push_cast
    ring
  rw [if_neg hit,show (X.filter (fun z => z=x))=∅ by ext z;simp;grind,card_empty]
  push_cast
  ring

set_option maxHeartbeats 1800000 in
theorem weighted56 (k : ℕ) (lo : 3≤k)
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (cap : ∀ Y : Finset I, Independent R Y → Y.card≤k) (U : Finset I) (uc : U.card=2*k+4)
    (outer : ∀ X : Finset I, X.card=2*k+1 → Miss R k X → ∀ x : I,x∉X → 3≤(nbr R X x).card)
    (sparse : ∀ X : Finset I, X⊆U → 7≤X.card → U.card=X.card+3 →
      (∀ i∈X,(nbr R X i).card=3) →
      (∀ i∈U,5≤(nbr R U i).card ∧ (nbr R U i).card≤6) →
      ∀ i∈U\X,(nbr R X i).card+1=(nbr R U i).card) :
    ∃ f : I→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset I,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0 := by
  classical
  have shape (X : Finset I) (xc : X.card=2*k+1) (miss : Miss R k X) :=
    exceptional R sym refl k (by omega) X (card_pos.mp (by omega)) xc.le (fun Y _ => cap Y) miss
  have deg (X : Finset I) (xc : X.card=2*k+1) (miss : Miss R k X) := (shape X xc miss).2.1
  have bounds (X : Finset I) (sub : X⊆U) (_xc : X.card=2*k+1) (x : I) :
      (nbr R X x).card+(U.card-X.card)≥(nbr R U x).card := by
    have inc : nbr R U x⊆nbr R X x ∪ (U\X) := by
      intro t h
      simp only [nbr,mem_filter,mem_union,mem_sdiff] at h ⊢
      tauto
    rw [←card_sdiff_of_subset sub]
    exact (card_le_card inc).trans (card_union_le _ _)
  by_cases high : ∃ x∈U,6<(nbr R U x).card
  · obtain ⟨x,hx,high⟩:=high
    obtain ⟨V,ok⟩:=transversal R sym refl (2*k+1) 3 (by omega) (U.erase x)
      (by rw [card_erase_of_mem hx];omega)
    let f (z : I) : ℚ:=(if z∈V then ((2*k+1:ℕ):ℚ) else 0)-1
    refine ⟨f,?_,?_⟩
    · intro z
      have big : 1<((2*k+1:ℕ):ℚ) := by exact_mod_cast (show 1<2*k+1 by omega)
      unfold f
      split <;> linarith
    intro X sub xc miss
    have out : x∉X := by
      intro h
      have := bounds X sub xc x
      have := deg X xc miss x h
      omega
    have one:=ok X (subset_erase.mpr ⟨sub,out⟩) (shape X xc miss)
    have same : X.filter (fun z => z∈V)=X∩V := by ext z;simp
    simp only [f,sum_sub_distrib,←sum_filter,same,sum_const,one,xc,nsmul_eq_mul]
    ring
  push Not at high
  by_cases low : ∃ x∈U,(nbr R U x).card≤4
  · obtain ⟨x,hx,low⟩:=low
    refine countWeight R x k 3 0 lo (by decide) (by omega) U ?_
    intro X sub xc miss
    by_cases xin : x∈X
    · rw [deg X xc miss x xin];simp
    have inc : nbr R X x⊆(nbr R U x).erase x := by
      intro t h
      obtain ⟨ht,rt⟩:=mem_filter.mp h
      exact mem_erase.mpr ⟨fun eq => xin (eq ▸ ht),mem_filter.mpr ⟨sub ht,rt⟩⟩
    have h:=card_le_card inc
    rw [card_erase_of_mem (show x∈nbr R U x from mem_filter.mpr ⟨hx,refl x⟩)] at h
    rw [if_neg xin]
    have := outer X xc miss x xin
    omega
  push Not at low
  have small (i : I) (hi : i∈U) : 5≤(nbr R U i).card ∧ (nbr R U i).card≤6 := ⟨low i hi,high i hi⟩
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<U.card by omega)
  have b:=small x hx
  refine countWeight R x k ((nbr R U x).card-1) ((nbr R U x).card-4) lo (by omega) (by omega) U ?_
  intro X sub xc miss
  by_cases hit : x∈X
  · rw [if_pos hit,deg X xc miss x hit];omega
  rw [if_neg hit]
  have := sparse X sub (by omega) (by omega) (deg X xc miss) small x (mem_sdiff.mpr ⟨hx,hit⟩)
  omega

end LongReturns.Seven56

/- The three omitted vertices must be independent. Every inner vertex
uses at least two crossing edges, leaving at most one unused incidence
among the three outer vertices. -/
namespace LongReturns.Seven56
open Finset

set_option maxHeartbeats 700000 in
theorem holes {I : Type} [DecidableEq I] (R : I→I→Prop)
    (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i) (U X : Finset I)
    (sub : X⊆U) (lo : 7≤X.card) (diff : U.card=X.card+3)
    (deg : ∀ i∈X,(nbr R X i).card=3)
    (small : ∀ i∈U,5≤(nbr R U i).card ∧ (nbr R U i).card≤6) :
    ∀ i∈U\X,(nbr R X i).card+1=(nbr R U i).card := by
  classical
  let Y:=U\X
  have yc : Y.card=3 := by unfold Y;rw [card_sdiff_of_subset sub];omega
  have yu : Y⊆U:=sdiff_subset
  have split (i : I) : (nbr R X i).card+(nbr R Y i).card=(nbr R U i).card := by
    have sep : Disjoint (nbr R X i) (nbr R Y i) := by
      apply disjoint_left.mpr
      intro j jx jy
      exact (mem_sdiff.mp (mem_filter.mp jy).1).2 (mem_filter.mp jx).1
    rw [←card_union_of_disjoint sep]
    apply congrArg Finset.card
    ext j
    simp only [nbr,Y,mem_filter,mem_union,mem_sdiff]
    have : j∈X → j∈U := fun h => sub h
    tauto
  have flip : (∑ i∈X,(nbr R Y i).card)=(∑ j∈Y,(nbr R X j).card) := by
    have count (i : I) (S : Finset I) :
        (nbr R S i).card=∑ j∈S,if R i j then 1 else 0 := by
      unfold nbr
      rw [card_eq_sum_ones,sum_filter]
    simp_rw [count]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [show R i j ↔ R j i from ⟨sym i j,sym j i⟩]
  have low : (∑ _i∈X,(2:ℕ))≤∑ i∈X,(nbr R Y i).card := by
    apply sum_le_sum
    intro i hi
    have := (small i (sub hi)).1
    have := split i
    have := deg i hi
    omega
  rw [sum_const,smul_eq_mul,flip] at low
  have self (i : I) (hi : i∈Y) : i∈nbr R Y i := mem_filter.mpr ⟨hi,refl i⟩
  have two (i j : I) (hi : i∈Y) (hj : j∈Y) (ne : i≠j) (edge : R i j) :
      (nbr R X i).card≤4 := by
    have js : j∈nbr R Y i := mem_filter.mpr ⟨hj,edge⟩
    have b:=card_le_card (show ({i,j}:Finset I)⊆nbr R Y i from
      insert_subset_iff.mpr ⟨self i hi,singleton_subset_iff.mpr js⟩)
    rw [card_pair ne] at b
    have := split i
    have := (small i (yu hi)).2
    omega
  intro i hi
  have one : nbr R Y i = {i} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (self i hi))
    intro j hj
    obtain ⟨jy,edge⟩:=mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra neq
    have ne : j≠i := neq
    have ci:=two i j hi jy ne.symm edge
    have cj:=two j i jy hi ne (sym i j edge)
    have upper : (∑ t∈Y,((nbr R X t).card+(if t=i then 1 else 0)+(if t=j then 1 else 0)))
        ≤ ∑ _t∈Y,(5:ℕ) := by
      apply sum_le_sum
      intro t ht
      by_cases ti : t=i
      · subst t
        simp [ne.symm,show (nbr R X i).card+1≤5 by omega]
      by_cases tj : t=j
      · subst t
        simp [ne,show (nbr R X j).card+1≤5 by omega]
      simp only [if_neg ti,if_neg tj,add_zero]
      have := card_pos.mpr ⟨t,self t ht⟩
      have := split t
      have := (small t (yu ht)).2
      omega
    have iy : i∈Y:=hi
    simp only [sum_add_distrib,sum_ite_eq',if_pos iy,if_pos jy,sum_const,smul_eq_mul,yc] at upper
    omega
  have b:=split i
  rwa [one,card_singleton] at b

end LongReturns.Seven56

/- An outside vertex must meet both independent halves obtained by
deleting any one of its neighbours in the exceptional graph. -/
namespace LongReturns.Seven56
open Finset CommonCore

set_option maxHeartbeats 1400000 in
theorem outer56 {I : Type} [DecidableEq I] [Fintype I]
    (R : I→I→Prop) (sym : ∀ i j,R i j → R j i) (refl : ∀ i,R i i)
    (k : ℕ) (lo : 3≤k) (X : Finset I) (xc : X.card=2*k+1)
    (cap : ∀ Y : Finset I,Independent R Y → Y.card≤k)
    (avoid : Miss R k X) (x : I) (out : x∉X) : 3≤(nbr R X x).card := by
  classical
  have inside (Y : Finset I) (_ : Y⊆X) (h : Independent R Y) := cap Y h
  have meet (Y : Finset I) (s : Y⊆X) (c : Y.card=k) (h : Independent R Y) :
      ∃ p∈Y,R x p := by
    by_contra! no
    have big := cap (insert x Y) (by
      intro i hi j hj d
      rcases mem_insert.mp hi with rfl|a <;> rcases mem_insert.mp hj with rfl|b
      · exact (d rfl).elim
      · exact no j b
      · exact fun e => no i a (sym _ _ e)
      · exact h _ a _ b d)
    rw [card_insert_of_notMem (fun m => out (s m)),c] at big
    omega
  have pos : X.Nonempty := card_pos.mp (by omega)
  have deg := (regular R sym refl k (by omega) X pos xc.le inside avoid).2
  obtain ⟨z,hz⟩ := pos
  obtain ⟨Y,ys,yc,yi,_,_⟩ := avoid z hz z hz (refl _)
  obtain ⟨y,hy,xy⟩ := meet Y ys yc yi
  have yx := ys hy
  have nn (i j : I) : j∈nbr R X i ↔ j∈X ∧ R i j := by simp [nbr]
  have count : ((nbr R X y).erase y).card=2 := by
    rw [card_erase_of_mem ((nn _ _).mpr ⟨yx,refl y⟩),deg y yx]
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<((nbr R X y).erase y).card by omega)
  have pair : ({a,b} : Finset I)=(nbr R X y).erase y :=
    eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_pair ab,count])
  obtain ⟨ax,ya⟩ := (nn _ _).mp (mem_erase.mp ha).2
  obtain ⟨bx,yb⟩ := (nn _ _).mp (mem_erase.mp hb).2
  obtain ⟨A,asub,ac,ai,yao,ao⟩ := avoid y yx a ax ya
  obtain ⟨B,bsub,bc,bi,ybo,bo⟩ := avoid y yx b bx yb
  have dis : Disjoint A B := by
    by_contra bad
    have lower := strictHall R sym refl k X inside avoid (A∩B)
      (inter_subset_left.trans asub)
      (fun i hi j hj => ai i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
      (not_disjoint_iff_nonempty_inter.mp bad)
    have sub : extN R X (A∩B) ⊆ (X\(A∪B)).erase y := by
      intro t ht
      obtain ⟨tx,i,hi,d,e⟩ := (edges _ _ _ _).mp ht
      obtain ⟨ia,ib⟩ := mem_inter.mp hi
      refine mem_erase.mpr ⟨?_,mem_sdiff.mpr ⟨tx,?_⟩⟩
      · intro h
        subst t
        have u : i∈({a,b} : Finset I) := by
          rw [pair]
          exact mem_erase.mpr ⟨d,(nn _ _).mpr ⟨asub ia,sym _ _ e⟩⟩
        rcases mem_insert.mp u with rfl|ib'
        · exact ao ia
        · exact bo (mem_singleton.mp ib' ▸ ib)
      · intro m
        rcases mem_union.mp m with ta|tb
        · exact ai _ ia _ ta d e
        · exact bi _ ib _ tb d e
    have upper := card_le_card sub
    have absent : y∈X\(A∪B) := mem_sdiff.mpr ⟨yx,by simp [yao,ybo]⟩
    rw [card_erase_of_mem absent,card_sdiff_of_subset (union_subset asub bsub)] at upper
    have eq := card_union_add_card_inter A B
    omega
  obtain ⟨u,ua,xu⟩ := meet A asub ac ai
  obtain ⟨v,vb,xv⟩ := meet B bsub bc bi
  have sub : ({y,u,v} : Finset I) ⊆ nbr R X x :=
    insert_subset ((nn _ _).mpr ⟨yx,xy⟩) (insert_subset ((nn _ _).mpr ⟨asub ua,xu⟩)
      (singleton_subset_iff.mpr ((nn _ _).mpr ⟨bsub vb,xv⟩)))
  have ne : u≠v := fun e => disjoint_left.mp dis ua (e.symm ▸ vb)
  have miss : y∉({u,v} : Finset I) := by
    intro h
    rcases mem_insert.mp h with rfl|eq
    · exact yao ua
    · exact ybo ((mem_singleton.mp eq).symm ▸ vb)
  have result := card_le_card sub
  rw [card_insert_of_notMem miss,card_pair ne] at result
  exact result

end LongReturns.Seven56

/- A scalar witness on the larger image eliminates exceptional images
of full first rank in one more affine-span step. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem selectWeighted (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ) (pos : 0<k)
    (u b : List α) (ru : (univ.image (fun q => M.evalFrom q u)).card≤k)
    (U : Finset Q) (sub : (univ.image (fun q => M.evalFrom q b))⊆U)
    (P : Finset Q→Prop) (f : Q→ℚ) (nz : ∀ z,f z≠0)
    (ok : ∀ X : Finset Q,X⊆U → X.card=k → P X → ∑ z∈X,f z=0) :
    ∃ w : List α,w.length≤u.length+b.length+(Fintype.card Q-1) ∧
      (univ.image (fun q => M.evalFrom q w)).card≤k ∧
      ¬((univ.image (fun q => M.evalFrom q w)).card=k ∧
        P (univ.image (fun q => M.evalFrom q w))) := by
  classical
  let Y:=univ.image (fun q => M.evalFrom q u)
  by_cases eq : Y.card=k
  swap
  · exact ⟨u,by omega,ru,fun bad => eq bad.1⟩
  let idx : Fin k ≃ Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  obtain ⟨v,vl,fail⟩:=CommonCore.breakCount k (by omega) M hs
    (fun z => f (M.evalFrom z b)) (fun i => (idx i).val) (fun z => nz _)
  let g (i : Fin k) := M.evalFrom (M.evalFrom (idx i).val v) b
  let Z := univ.image g
  have image : (univ.image (fun q => M.evalFrom q (u++v++b)))=Z := by
    ext z
    constructor
    · intro h
      obtain ⟨q,_,rfl⟩:=mem_image.mp h
      let y : Y := ⟨_,mem_image_of_mem _ (mem_univ q)⟩
      refine mem_image.mpr ⟨idx.symm y,mem_univ _,?_⟩
      simp [g,y,DFA.evalFrom_of_append]
    · intro h
      obtain ⟨i,_,rfl⟩:=mem_image.mp h
      obtain ⟨q,_,hq⟩:=mem_image.mp (idx i).property
      refine mem_image.mpr ⟨q,mem_univ _,?_⟩
      simp [g,DFA.evalFrom_of_append,hq]
  have small : Z.card≤k:=card_image_le.trans (by simp)
  refine ⟨u++v++b,by simp only [List.length_append];omega,by rw [image];exact small,?_⟩
  rw [image]
  intro bad
  have inside : Z⊆U := by
    intro z h
    obtain ⟨i,_,rfl⟩:=mem_image.mp h
    exact sub (mem_image_of_mem _ (mem_univ _))
  have inj : Set.InjOn g (univ : Finset (Fin k)) :=
    injOn_of_card_image_eq (by change Z.card=_;rw [bad.1];simp)
  apply fail
  change (∑ i, f (g i))=0
  rw [←sum_image inj]
  change (∑ z∈Z, f z)=0
  exact ok _ inside bad.1 bad.2

theorem twoWide (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 3≤k) (ge : 2*k+4≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+4)
    (B : ℕ) (price : PairIn M (k+1) B)
    (exist : ∀ (R : Q→Q→Prop), (∀ i j,R i j → R j i) → (∀ i,R i i) →
      (∀ Y : Finset Q, CommonCore.Independent R Y → Y.card≤k) →
      ∀ U : Finset Q, U.card=2*k+4 → ∃ f : Q→ℚ, (∀ z,f z≠0) ∧
      ∀ X : Finset Q,X⊆U → X.card=2*k+1 → Miss R k X → ∑ z ∈ X,f z=0) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  let R := Cheap M B
  have sym (i j : Q) (h : R i j) : R j i:=h.symm
  have refl (i : Q) : R i i:=Cheap.refl _ _ _
  have cap : ∀ Y : Finset Q, Independent R Y → Y.card≤k:=upper M k B price
  obtain ⟨U,sub,_,uc⟩:=exists_subsuperset_card_eq
    (subset_univ (univ.image (fun q => M.evalFrom q b))) rb (by simpa using ge)
  obtain ⟨f,nz,ok⟩:=exist R sym refl cap U uc
  obtain ⟨w,wl,small,good⟩:=selectWeighted M hs (2*k+1) (by omega)
    u b ru U sub (Miss R k) f nz ok
  have pos : (univ.image (fun q => M.evalFrom q w)).Nonempty:=
    ⟨_,mem_image_of_mem _ (mem_univ M.start)⟩
  have hit : ¬Miss R k (univ.image (fun q => M.evalFrom q w)) := by
    intro avoid
    exact good ⟨(regular R sym refl k (by omega) _ pos small (fun X _ => cap X) avoid).1,avoid⟩
  exact SplitWindow.relax (testEdge M hs k B (by omega) w hit) (by omega)

end LongReturns.Seven56

/- At k at least three the second independent projection can be three
labels larger than the first. No transitivity or strong connectivity. -/
namespace LongReturns.Seven56
open Finset CommonCore ChromaticFive
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem threeExtra (M : DFA α Q) (hs : M.IsSynchronizing) (k : ℕ)
    (lo : 3≤k) (ge : 2*k+4≤Fintype.card Q)
    (u b : List α)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤2*k+1)
    (rb : (univ.image (fun q => M.evalFrom q b)).card≤2*k+4)
    (B : ℕ) (price : PairIn M (k+1) B) :
    PairIn M k (B+u.length+b.length+2*(Fintype.card Q-1)) := by
  refine twoWide M hs k lo ge u b ru rb B price ?_
  intro R sym refl cap U uc
  exact weighted56 k lo R sym refl cap U uc
    (fun X xc miss => outer56 R sym refl k lo X xc cap miss)
    (fun X => holes R sym refl U X)

end LongReturns.Seven56

/- Two independent low-rank words. All collision prices concern
arbitrary subsets of physical states of the specified cardinality. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem shortOdd56 : Palette55.ShortOddCover := by
  intro g r ge odd size I dec R sym U uc small
  exact OddProjection.rainbow sym ge odd U (by omega) small

theorem advance (M : DFA α Q) (k B : ℕ) (p : PairIn M k B) (b : List α)
    (rank : (univ.image (fun q => M.evalFrom q b)).card ≤ k) :
    ∃ u : List α, u.length ≤ b.length+B ∧
      (univ.image (fun q => M.evalFrom q u)).card ≤ k-1 := by
  obtain ⟨u,ul,hu⟩ := ChromaticFive.drop M k B p _ rank
  refine ⟨b++u,by rw [List.length_append];omega,?_⟩
  simpa [image_image,Function.comp_def,DFA.evalFrom_of_append] using hu

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem elevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+423≤41*b.length+35*u10.length+75*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eleven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+773≤111*b.length+110*Fintype.card Q := by
  have p:=start M hs b 11 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 11 _ p b rank
  obtain ⟨w,hw,wl⟩:=elevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩

end LongReturns.Prices56

/- Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+260≤33*b.length+21*u9.length+53*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+449≤75*b.length+74*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenExtraLongTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+257≤36*b.length+19*u9.length+54*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenExtraLong (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+428≤74*b.length+73*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenExtraLongTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem elevenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+405≤41*b.length+33*u10.length+73*Fintype.card Q := by
  have p10:=start M hs u10 10 (by decide) (by omega) r10
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem elevenExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+735≤107*b.length+106*Fintype.card Q := by
  have p:=start M hs b 11 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 11 _ p b rank
  obtain ⟨w,hw,wl⟩:=elevenExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.Prices56

/- Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem sevenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b u6 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7)
    (r6 : (univ.image (fun q => M.evalFrom q u6)).card≤6) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+54≤8*b.length+9*u6.length+16*Fintype.card Q := by
  have p6:=start M hs u6 6 (by decide) (by omega) r6
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 7 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 7 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs b 5 7 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have p2:=AffinePrices.payRank M hs u6 6 _ (by omega) (by omega) c5
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem seven (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 7≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+108≤26*b.length+25*Fintype.card Q := by
  have p:=start M hs b 7 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 7 _ p b rank
  obtain ⟨w,hw,wl⟩:=sevenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem eightTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+101≤14*b.length+12*u7.length+25*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 8 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 8 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 8 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have p2:=AffinePrices.payRank M hs b 8 _ (by omega) (by omega) c7
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eight (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 8≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+185≤38*b.length+37*Fintype.card Q := by
  have p:=start M hs b 8 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem nineTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u8 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9)
    (r8 : (univ.image (fun q => M.evalFrom q u8)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+152≤18*b.length+18*u8.length+35*Fintype.card Q := by
  have p8:=start M hs u8 8 (by decide) (by omega) r8
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 9 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 9 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 9 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 9 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have p2:=AffinePrices.payRank M hs u8 8 _ (by omega) (by omega) c7
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem nine (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+296≤54*b.length+53*Fintype.card Q := by
  have p:=start M hs b 9 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 9 _ p b rank
  obtain ⟨w,hw,wl⟩:=nineTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+281≤28*b.length+26*u9.length+53*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem ten (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 10≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+515≤80*b.length+79*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.Prices56

/- Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem eightWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b u7 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8)
    (r7 : (univ.image (fun q => M.evalFrom q u7)).card≤7) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+91≤16*b.length+10*u7.length+25*Fintype.card Q := by
  have p7:=start M hs u7 7 (by decide) (by omega) r7
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 8 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 8 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs b 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 b
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 8 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have p2:=AffinePrices.payRank M hs b 8 _ (by omega) (by omega) c7
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem eightWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 9≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤8) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+161≤36*b.length+35*Fintype.card Q := by
  have p:=start M hs b 8 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 8 _ p b rank
  obtain ⟨w,hw,wl⟩:=eightWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+260≤31*b.length+23*u9.length+53*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=Palette55.step M hs u7 5 7 (by decide) (by decide) r7
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c3
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+467≤77*b.length+76*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem twelveWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u11 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12)
    (r11 : (univ.image (fun q => M.evalFrom q u11)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+692≤65*b.length+46*u11.length+110*Fintype.card Q := by
  have p11:=start M hs u11 11 (by decide) (by omega) r11
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 12 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 12 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 12 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 12 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs b 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem twelveWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1198≤157*b.length+156*Fintype.card Q := by
  have p:=start M hs b 12 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 12 _ p b rank
  obtain ⟨w,hw,wl⟩:=twelveWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem fourteenWideTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b u13 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14)
    (r13 : (univ.image (fun q => M.evalFrom q u13)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1723≤136*b.length+83*u13.length+218*Fintype.card Q := by
  have p13:=start M hs u13 13 (by decide) (by omega) r13
  obtain ⟨u12,l12,r12⟩:=advance M 13 _ p13 u13 r13
  have p12:=reuse M hs b 12 14 11 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p13
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 14 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 14 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 14 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 14 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 14 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=Seven56.twoWords M hs 6 (by decide) (by omega) u13 b
    (by omega) (by omega) _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 u13
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have c13:=Palette55.step M hs b 13 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c11
  have p2:=AffinePrices.payRank M hs b 14 _ (by omega) (by omega) c13
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem fourteenWide (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+2802≤302*b.length+301*Fintype.card Q := by
  have p:=start M hs b 14 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 14 _ p b rank
  obtain ⟨w,hw,wl⟩:=fourteenWideTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.Prices56

/- Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem twelveTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 12≤Fintype.card Q)
    (b u11 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12)
    (r11 : (univ.image (fun q => M.evalFrom q u11)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+737≤60*b.length+51*u11.length+110*Fintype.card Q := by
  have p11:=start M hs u11 11 (by decide) (by omega) r11
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 12 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 12 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 12 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 12 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs b 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem twelve (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 12≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1298≤162*b.length+161*Fintype.card Q := by
  have p:=start M hs b 12 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 12 _ p b rank
  obtain ⟨w,hw,wl⟩:=twelveTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem thirteenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u12 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤13)
    (r12 : (univ.image (fun q => M.evalFrom q u12)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1105≤91*b.length+64*u12.length+154*Fintype.card Q := by
  have p12:=start M hs u12 12 (by decide) (by omega) r12
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 13 10 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 13 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 13 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 13 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 13 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs u12 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r12 _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 13 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 13 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs u12 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem thirteen (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1873≤219*b.length+218*Fintype.card Q := by
  have p:=start M hs b 13 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 13 _ p b rank
  obtain ⟨w,hw,wl⟩:=thirteenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem fourteenTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 14≤Fintype.card Q)
    (b u13 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14)
    (r13 : (univ.image (fun q => M.evalFrom q u13)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1789≤130*b.length+89*u13.length+218*Fintype.card Q := by
  have p13:=start M hs u13 13 (by decide) (by omega) r13
  obtain ⟨u12,l12,r12⟩:=advance M 13 _ p13 u13 r13
  have p12:=reuse M hs b 12 14 11 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p13
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 14 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 14 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 14 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 14 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 14 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs u12 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r12 _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 u13
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have c13:=Palette55.step M hs b 13 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c11
  have p2:=AffinePrices.payRank M hs b 14 _ (by omega) (by omega) c13
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem fourteen (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 14≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+2946≤308*b.length+307*Fintype.card Q := by
  have p:=start M hs b 14 (by decide) ge rank
  obtain ⟨u,ul,ru⟩:=advance M 14 _ p b rank
  obtain ⟨w,hw,wl⟩:=fourteenTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.Prices56

/- Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem tenLongTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+257≤34*b.length+21*u9.length+54*Fintype.card Q := by
  have p9:=start M hs u9 9 (by decide) (by omega) r9
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 10 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 10 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 10 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs b 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.twoWords M hs 3 (by decide) (by omega) u7 u9
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 10 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs b 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem tenLong (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤10) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+446≤76*b.length+75*Fintype.card Q := by
  have p:=start M hs b 10 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 10 _ p b rank
  obtain ⟨w,hw,wl⟩:=tenLongTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem twelveLongTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u11 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12)
    (r11 : (univ.image (fun q => M.evalFrom q u11)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+700≤71*b.length+42*u11.length+112*Fintype.card Q := by
  have p11:=start M hs u11 11 (by decide) (by omega) r11
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 12 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 12 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 12 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 12 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 u11
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs b 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem twelveLong (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1162≤155*b.length+154*Fintype.card Q := by
  have p:=start M hs b 12 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 12 _ p b rank
  obtain ⟨w,hw,wl⟩:=twelveLongTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem fourteenLongTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b u13 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14)
    (r13 : (univ.image (fun q => M.evalFrom q u13)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1747≤145*b.length+77*u13.length+221*Fintype.card Q := by
  have p13:=start M hs u13 13 (by decide) (by omega) r13
  obtain ⟨u12,l12,r12⟩:=advance M 13 _ p13 u13 r13
  have p12:=reuse M hs b 12 14 11 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p13
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 14 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 14 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 14 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 14 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 14 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=Seven56.twoWords M hs 6 (by decide) (by omega) u13 b
    (by omega) (by omega) _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 u13
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=reuse M hs u8 4 8 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r8 _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have c13:=Palette55.step M hs b 13 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c11
  have p2:=AffinePrices.payRank M hs b 14 _ (by omega) (by omega) c13
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem fourteenLong (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+2748≤299*b.length+298*Fintype.card Q := by
  have p:=start M hs b 14 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 14 _ p b rank
  obtain ⟨w,hw,wl⟩:=fourteenLongTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.Prices56

/- Several routes can be tried with the same two words. The two rank
hypotheses are separate and the price can be fixed in advance. -/
namespace LongReturns.Frontier56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def single (m t n L : ℕ) : Prop :=
  (7≤n ∧ m≤7 ∧ 26*t+25*n≤L+108) ∨
  (8≤n ∧ m≤8 ∧ 38*t+37*n≤L+185) ∨
  (9≤n ∧ m≤9 ∧ 54*t+53*n≤L+296) ∨
  (10≤n ∧ m≤10 ∧ 80*t+79*n≤L+515) ∨
  (11≤n ∧ m≤11 ∧ 111*t+110*n≤L+773) ∨
  (12≤n ∧ m≤12 ∧ 162*t+161*n≤L+1298) ∨
  (13≤n ∧ m≤13 ∧ 219*t+218*n≤L+1873) ∨
  (14≤n ∧ m≤14 ∧ 308*t+307*n≤L+2946) ∨
  (9≤n ∧ m≤8 ∧ 36*t+35*n≤L+161) ∨
  (11≤n ∧ m≤10 ∧ 77*t+76*n≤L+467) ∨
  (13≤n ∧ m≤12 ∧ 157*t+156*n≤L+1198) ∨
  (15≤n ∧ m≤14 ∧ 302*t+301*n≤L+2802) ∨
  (11≤n ∧ m≤10 ∧ 76*t+75*n≤L+446) ∨
  (13≤n ∧ m≤12 ∧ 155*t+154*n≤L+1162) ∨
  (15≤n ∧ m≤14 ∧ 299*t+298*n≤L+2748)

def adjacent (m k t s n L : ℕ) : Prop :=
  (7≤n ∧ m≤7 ∧ k≤6 ∧ 8*t+9*s+16*n≤L+54) ∨
  (8≤n ∧ m≤8 ∧ k≤7 ∧ 14*t+12*s+25*n≤L+101) ∨
  (9≤n ∧ m≤9 ∧ k≤8 ∧ 18*t+18*s+35*n≤L+152) ∨
  (10≤n ∧ m≤10 ∧ k≤9 ∧ 28*t+26*s+53*n≤L+281) ∨
  (11≤n ∧ m≤11 ∧ k≤10 ∧ 41*t+35*s+75*n≤L+423) ∨
  (12≤n ∧ m≤12 ∧ k≤11 ∧ 60*t+51*s+110*n≤L+737) ∨
  (13≤n ∧ m≤13 ∧ k≤12 ∧ 91*t+64*s+154*n≤L+1105) ∨
  (14≤n ∧ m≤14 ∧ k≤13 ∧ 130*t+89*s+218*n≤L+1789) ∨
  (9≤n ∧ m≤8 ∧ k≤7 ∧ 16*t+10*s+25*n≤L+91) ∨
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 31*t+23*s+53*n≤L+260) ∨
  (13≤n ∧ m≤12 ∧ k≤11 ∧ 65*t+46*s+110*n≤L+692) ∨
  (15≤n ∧ m≤14 ∧ k≤13 ∧ 136*t+83*s+218*n≤L+1723) ∨
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 34*t+21*s+54*n≤L+257) ∨
  (13≤n ∧ m≤12 ∧ k≤11 ∧ 71*t+42*s+112*n≤L+700) ∨
  (15≤n ∧ m≤14 ∧ k≤13 ∧ 145*t+77*s+221*n≤L+1747)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem payOne (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α) (L : ℕ)
    (h : single (univ.image (fun q => M.evalFrom q b)).card b.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.seven M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eight M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.nine M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.ten M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eleven M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelve M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteen M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteen M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eightWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenWide M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenLong M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveLong M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenLong M hs ge b r
    exact ⟨w,hw,by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem payTwo (M : DFA α Q) (hs : M.IsSynchronizing) (b u : List α) (L : ℕ)
    (h : adjacent (univ.image (fun q => M.evalFrom q b)).card
      (univ.image (fun q => M.evalFrom q u)).card b.length u.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.sevenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eightTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.nineTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.eightWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenWideTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩

theorem twelveFrom150 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤12) (ge : 150≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.twelveLong M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 150 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem thirteenFrom213 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤13) (ge : 213≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.thirteen M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 213 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem fourteenFrom292 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤14) (ge : 292≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.fourteenLong M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 292 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

end LongReturns.Frontier56

/- Uniform prices for words chosen independently, including transient states. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem twelveExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u11 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12)
    (r11 : (univ.image (fun q => M.evalFrom q u11)).card≤11) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+654≤66*b.length+41*u11.length+106*Fintype.card Q := by
  have p11:=start M hs u11 11 (by decide) (by omega) r11
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 12 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 12 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 12 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 12 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.threeExtra M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 12 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs b 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem twelveExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1105≤148*b.length+147*Fintype.card Q := by
  have p:=start M hs b 12 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 12 _ p b rank
  obtain ⟨w,hw,wl⟩:=twelveExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem thirteenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b u12 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤13)
    (r12 : (univ.image (fun q => M.evalFrom q u12)).card≤12) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1056≤83*b.length+65*u12.length+147*Fintype.card Q := by
  have p12:=start M hs u12 12 (by decide) (by omega) r12
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 13 10 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 13 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 13 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 13 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 13 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs u12 6 12 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r12 _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.twoWords M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.threeExtra M hs 4 (by decide) (by omega) u9 u12
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 13 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 13 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have p2:=AffinePrices.payRank M hs u12 12 _ (by omega) (by omega) c11
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem thirteenExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 13≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1836≤213*b.length+212*Fintype.card Q := by
  have p:=start M hs b 13 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 13 _ p b rank
  obtain ⟨w,hw,wl⟩:=thirteenExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem fourteenExtraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b u13 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14)
    (r13 : (univ.image (fun q => M.evalFrom q u13)).card≤13) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+1654≤138*b.length+75*u13.length+212*Fintype.card Q := by
  have p13:=start M hs u13 13 (by decide) (by omega) r13
  obtain ⟨u12,l12,r12⟩:=advance M 13 _ p13 u13 r13
  have p12:=reuse M hs b 12 14 11 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p13
  obtain ⟨u11,l11,r11⟩:=advance M 12 _ p12 u12 r12
  have p11:=reuse M hs b 11 14 9 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p12
  obtain ⟨u10,l10,r10⟩:=advance M 11 _ p11 u11 r11
  have p10:=reuse M hs b 10 14 7 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p11
  obtain ⟨u9,l9,r9⟩:=advance M 10 _ p10 u10 r10
  have p9:=reuse M hs b 9 14 5 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 14 3 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 14 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=Seven56.twoWords M hs 6 (by decide) (by omega) u13 b
    (by omega) (by omega) _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=Seven56.threeExtra M hs 5 (by decide) (by omega) u11 b
    (by omega) (by omega) _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.threeExtra M hs 4 (by decide) (by omega) u9 u12
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=reuse M hs u6 3 6 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r6 _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs u11 7 11 (by decide) (by decide) r11
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have c11:=Palette55.step M hs b 11 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c9
  have c13:=Palette55.step M hs b 13 14 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c11
  have p2:=AffinePrices.payRank M hs b 14 _ (by omega) (by omega) c13
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem fourteenExtra (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 15≤Fintype.card Q)
    (b : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤14) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+2629≤288*b.length+287*Fintype.card Q := by
  have p:=start M hs b 14 (by decide) (by omega) rank
  obtain ⟨u,ul,ru⟩:=advance M 14 _ p b rank
  obtain ⟨w,hw,wl⟩:=fourteenExtraTwo M hs ge b u rank ru
  exact ⟨w,hw,by omega⟩


end LongReturns.Prices56

/- The three-extra-label tests complement the previous single and
two-word inequalities. The longer-rank word can be chosen independently. -/
namespace LongReturns.Frontier56
open Finset
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

def moreOne (m t n L : ℕ) : Prop :=
  (11≤n ∧ m≤10 ∧ 75*t+74*n≤L+449) ∨
  (11≤n ∧ m≤10 ∧ 74*t+73*n≤L+428) ∨
  (11≤n ∧ m≤11 ∧ 107*t+106*n≤L+735) ∨
  (13≤n ∧ m≤12 ∧ 148*t+147*n≤L+1105) ∨
  (13≤n ∧ m≤13 ∧ 213*t+212*n≤L+1836) ∨
  (15≤n ∧ m≤14 ∧ 288*t+287*n≤L+2629)

def moreTwo (m k t s n L : ℕ) : Prop :=
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 33*t+21*s+53*n≤L+260) ∨
  (11≤n ∧ m≤10 ∧ k≤9 ∧ 36*t+19*s+54*n≤L+257) ∨
  (11≤n ∧ m≤11 ∧ k≤10 ∧ 41*t+33*s+73*n≤L+405) ∨
  (13≤n ∧ m≤12 ∧ k≤11 ∧ 66*t+41*s+106*n≤L+654) ∨
  (13≤n ∧ m≤13 ∧ k≤12 ∧ 83*t+65*s+147*n≤L+1056) ∨
  (15≤n ∧ m≤14 ∧ k≤13 ∧ 138*t+75*s+212*n≤L+1654)

theorem extraOne (M : DFA α Q) (hs : M.IsSynchronizing) (b : List α) (L : ℕ)
    (h : moreOne (univ.image (fun q => M.evalFrom q b)).card b.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩ | ⟨ge,r,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLong M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenExtra M hs ge b r
    exact ⟨w,hw,by omega⟩

theorem extraTwo (M : DFA α Q) (hs : M.IsSynchronizing) (b u : List α) (L : ℕ)
    (h : moreTwo (univ.image (fun q => M.evalFrom q b)).card
      (univ.image (fun q => M.evalFrom q u)).card b.length u.length (Fintype.card Q) L) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ L := by
  rcases h with ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩ | ⟨ge,r,k,p⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.tenExtraLongTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.elevenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.twelveExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.thirteenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩
  · obtain ⟨w,hw,wl⟩:=Prices56.fourteenExtraTwo M hs ge b u r k
    exact ⟨w,hw,by omega⟩

theorem twelveFrom143 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤12) (ge : 143≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.twelveExtra M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 143 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem thirteenFrom207 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤13) (ge : 207≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.thirteenExtra M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 207 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

theorem fourteenFrom281 (M : DFA α Q) (hs : M.IsSynchronizing) (a : α)
    (rank : (univ.image (fun q => M.step q a)).card≤14) (ge : 281≤Fintype.card Q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  obtain ⟨w,hw,wl⟩:=Prices56.fourteenExtra M hs (by omega) [a] rank
  simp only [List.length_singleton] at wl
  have line:=Window54.line 281 (Fintype.card Q) (by decide) ge
  rw [Window54.cap,if_neg (not_lt.mpr ge)] at line
  exact ⟨w,hw,by omega⟩

end LongReturns.Frontier56


/- Refine the rank-11 price by separating the actual rank-nine word
from the universal price for a collision in a ten-set. The words are
independent. No connectivity hypothesis is needed. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem threeCosts (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (C : ℕ) (p10 : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+234≤41*b.length+8*u10.length+6*u9.length+54*Fintype.card Q+13*C := by
  have p9:=reuse M hs b 9 11 8 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p10
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

theorem threeWords (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u z : List α) (rb : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (rz : (univ.image (fun q => M.evalFrom q z)).card≤9) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+351≤41*b.length+21*u.length+6*z.length+67*Fintype.card Q := by
  have p:=start M hs u 10 (by decide) (by omega) ru
  obtain ⟨w,hw,wl⟩:=threeCosts M hs ge b u z rb ru rz _ p
  exact ⟨w,hw,by omega⟩
end LongReturns.Prices56


namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
variable {α Q : Type} [Fintype Q] [DecidableEq Q]
theorem withTen56 (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u : List α) (rb : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (ru : (univ.image (fun q => M.evalFrom q u)).card≤10)
    (C : ℕ) (p : PairIn M 10 C) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+234≤41*b.length+14*u.length+54*Fintype.card Q+19*C := by
  obtain ⟨z,zl,rz⟩:=advance M 10 _ p u ru
  obtain ⟨w,hw,wl⟩:=threeCosts M hs ge b u z rb ru rz _ p
  exact ⟨w,hw,by omega⟩

end LongReturns.Prices56

/- Price the last eight steps of rank decrease from an independent nine-set pair price. -/
namespace LongReturns.Prices56
open Finset ChromaticFive LowWord.Reuse OddCycle
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 8192 in
theorem nineCosts (M : DFA α Q) (hs : M.IsSynchronizing) (ge : 11≤Fintype.card Q)
    (b u10 u9 : List α) (rank : (univ.image (fun q => M.evalFrom q b)).card≤11)
    (r10 : (univ.image (fun q => M.evalFrom q u10)).card≤10)
    (r9 : (univ.image (fun q => M.evalFrom q u9)).card≤9)
    (q : ℕ) (p9 : PairIn M 9 q) :
    ∃ w : List α,M.IsSynchronizingWord w ∧
      w.length+130≤28*b.length+8*u10.length+6*u9.length+41*Fintype.card Q+13*q := by
  obtain ⟨u8,l8,r8⟩:=advance M 9 _ p9 u9 r9
  have p8:=reuse M hs b 8 11 6 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p9
  obtain ⟨u7,l7,r7⟩:=advance M 8 _ p8 u8 r8
  have p7:=reuse M hs b 7 11 4 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p8
  obtain ⟨u6,l6,r6⟩:=advance M 7 _ p7 u7 r7
  have p6:=reuse M hs b 6 11 2 (by decide) (by omega)
    (by decide) (by decide) (by decide) rank _ p7
  obtain ⟨u5,l5,r5⟩:=advance M 6 _ p6 u6 r6
  have p5:=reuse M hs u10 5 10 1 (by decide) (by omega)
    (by decide) (by decide) (by decide) r10 _ p6
  obtain ⟨u4,l4,r4⟩:=advance M 5 _ p5 u5 r5
  have p4:=Seven56.twoWords M hs 4 (by decide) (by omega) u9 b
    (by omega) (by omega) _ p5
  obtain ⟨u3,l3,r3⟩:=advance M 4 _ p4 u4 r4
  have p3:=Seven56.threeExtra M hs 3 (by decide) (by omega) u7 u10
    (by omega) (by omega) _ p4
  obtain ⟨u2,l2,r2⟩:=advance M 3 _ p3 u3 r3
  have c3:=fourPaint M _ p3
  have c5:=globalStep M 4 _ _ (by decide) c3 p5
  have c7:=Palette55.step M hs b 7 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c5
  have c9:=Palette55.step M hs b 9 11 (by decide) (by decide) rank
    (shortOdd56 _ _ (by decide) (by decide) (by decide)) _ c7
  have p2:=AffinePrices.payRank M hs u10 10 _ (by omega) (by omega) c9
  obtain ⟨w,wl,hw⟩:=advance M 2 _ p2 u2 r2
  exact ⟨w,sync_of_one M hw,by omega⟩

end LongReturns.Prices56

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro α Q inst dec M
  dsimp only
  intro hs
  refine ⟨?_,?_,?_,?_⟩
  · intro b u L
    intro pay
    rcases pay with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 7*b.length+5*u.length+11*Fintype.card Q≤L+32 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.sixTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 17*b.length+16*Fintype.card Q≤L+57 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.six M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 7*b.length+10*u.length+16*Fintype.card Q≤L+54 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.sevenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 27*b.length+26*Fintype.card Q≤L+114 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.seven M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 16*b.length+12*u.length+27*Fintype.card Q≤L+111 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.eightTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 40*b.length+39*Fintype.card Q≤L+195 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.eight M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 20*b.length+20*u.length+39*Fintype.card Q≤L+184 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.nineTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 60*b.length+59*Fintype.card Q≤L+344 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.nine M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 36*b.length+25*u.length+60*Fintype.card Q≤L+330 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.tenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 86*b.length+85*Fintype.card Q≤L+555 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.ten M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 47*b.length+36*u.length+82*Fintype.card Q≤L+505 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Projected55.elevenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 119*b.length+118*Fintype.card Q≤L+865 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Projected55.eleven M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 6*b.length+6*u.length+11*Fintype.card Q≤L+32 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.sixTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 18*b.length+17*Fintype.card Q≤L+62 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.six M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 15*b.length+13*u.length+27*Fintype.card Q≤L+111 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.eightTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 41*b.length+40*Fintype.card Q≤L+202 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.eight M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 35*b.length+26*u.length+60*Fintype.card Q≤L+330 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.OddPrices.tenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 87*b.length+86*Fintype.card Q≤L+564 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.ExtraPrices.ten M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 8*b.length+9*u.length+16*Fintype.card Q≤L+54 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.sevenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 26*b.length+25*Fintype.card Q≤L+108 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.seven M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 14*b.length+12*u.length+25*Fintype.card Q≤L+101 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.eightTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 38*b.length+37*Fintype.card Q≤L+185 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.eight M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 18*b.length+18*u.length+35*Fintype.card Q≤L+152 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.nineTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 54*b.length+53*Fintype.card Q≤L+296 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.nine M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 28*b.length+26*u.length+53*Fintype.card Q≤L+281 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 80*b.length+79*Fintype.card Q≤L+515 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.ten M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 41*b.length+35*u.length+75*Fintype.card Q≤L+423 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.elevenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 111*b.length+110*Fintype.card Q≤L+773 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.eleven M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 60*b.length+51*u.length+110*Fintype.card Q≤L+737 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 162*b.length+161*Fintype.card Q≤L+1298 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelve M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 91*b.length+64*u.length+154*Fintype.card Q≤L+1105 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.thirteenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 219*b.length+218*Fintype.card Q≤L+1873 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.thirteen M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 130*b.length+89*u.length+218*Fintype.card Q≤L+1789 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 308*b.length+307*Fintype.card Q≤L+2946 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteen M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 16*b.length+10*u.length+25*Fintype.card Q≤L+91 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.eightWideTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 36*b.length+35*Fintype.card Q≤L+161 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.eightWide M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 31*b.length+23*u.length+53*Fintype.card Q≤L+260 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenWideTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 77*b.length+76*Fintype.card Q≤L+467 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenWide M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 65*b.length+46*u.length+110*Fintype.card Q≤L+692 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveWideTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 157*b.length+156*Fintype.card Q≤L+1198 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveWide M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 136*b.length+83*u.length+218*Fintype.card Q≤L+1723 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenWideTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 302*b.length+301*Fintype.card Q≤L+2802 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenWide M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 34*b.length+21*u.length+54*Fintype.card Q≤L+257 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenLongTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 76*b.length+75*Fintype.card Q≤L+446 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenLong M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 71*b.length+42*u.length+112*Fintype.card Q≤L+700 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveLongTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 155*b.length+154*Fintype.card Q≤L+1162 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveLong M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 145*b.length+77*u.length+221*Fintype.card Q≤L+1747 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenLongTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 299*b.length+298*Fintype.card Q≤L+2748 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenLong M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 33*b.length+21*u.length+53*Fintype.card Q≤L+260 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenExtraTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 75*b.length+74*Fintype.card Q≤L+449 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenExtra M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 36*b.length+19*u.length+54*Fintype.card Q≤L+257 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenExtraLongTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 74*b.length+73*Fintype.card Q≤L+428 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.tenExtraLong M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 41*b.length+33*u.length+73*Fintype.card Q≤L+405 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.elevenExtraTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 107*b.length+106*Fintype.card Q≤L+735 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.elevenExtra M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 66*b.length+41*u.length+106*Fintype.card Q≤L+654 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveExtraTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 148*b.length+147*Fintype.card Q≤L+1105 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.twelveExtra M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 83*b.length+65*u.length+147*Fintype.card Q≤L+1056 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.thirteenExtraTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 213*b.length+212*Fintype.card Q≤L+1836 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.thirteenExtra M hs ge b rk
        exact ⟨w,hw,by omega⟩
    · rcases p with ⟨ge,rk,⟨ru,p⟩|p⟩
      · change 138*b.length+75*u.length+212*Fintype.card Q≤L+1654 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenExtraTwo M hs ge b u rk (by omega)
        exact ⟨w,hw,by omega⟩
      · change 288*b.length+287*Fintype.card Q≤L+2629 at p
        obtain ⟨w,hw,wl⟩ := LongReturns.Prices56.fourteenExtra M hs ge b rk
        exact ⟨w,hw,by omega⟩
  · intro a
    rintro (⟨r,n⟩ | ⟨r,n⟩ | ⟨r,n⟩)
    · exact LongReturns.Frontier56.twelveFrom143 M hs a r n
    · exact LongReturns.Frontier56.thirteenFrom207 M hs a r n
    · exact LongReturns.Frontier56.fourteenFrom281 M hs a r n
  · intro b u z ge rb ru rz
    constructor
    · obtain ⟨w,hw,wl⟩:=LongReturns.Prices56.threeWords M hs ge b u z rb ru rz
      exact ⟨w,hw,by omega⟩
    intro E p
    obtain ⟨w,hw,wl⟩:=LongReturns.Prices56.nineCosts M hs ge b u z rb ru rz E p
    exact ⟨w,hw,by omega⟩
  · intro b u ge rb ru C p
    obtain ⟨w,hw,wl⟩:=LongReturns.Prices56.withTen56 M hs ge b u rb ru C p
    exact ⟨w,hw,by omega⟩
