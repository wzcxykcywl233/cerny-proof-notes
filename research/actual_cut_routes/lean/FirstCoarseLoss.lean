import CoarseReverseBudget
import StrongUniformReset

/-! The first failure is selected from genuine original words. Every
short permutation which preserves the blocks is quiet. -/
namespace FirstCoarseLoss
open Finset Module SaturatedRows MooreUnit CoarseReverseBudget PhysicalOrbitPrice UniformPhaseData
variable {Q I B A : Type*} [Fintype I] [Fintype Q] [Fintype B]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → B)
def First (w : List A) := ¬quiet M e (E ∘ c) E w ∧ ∀u : List A,u.length<w.length → quiet M e (E ∘ c) E u

theorem tallied (f : I → I) (one : Function.Injective f) : tally (E ∘ f)=tally E := by
  simpa only [push_tally,Function.comp_def,Function.id_def] using congrArg (push E) (bij one)

theorem shortQuiet (D : ℕ) (perm : ∀u : Window A D,Function.Injective (ret M e c u.val))
    (inv : invariant M e c E D) (u : List A) (ud : u.length ≤ D) : quiet M e (E ∘ c) E u :=by
  have base : Function.Injective (c ∘ e):=perm ⟨[],by simp⟩
  exact ⟨(tallied E _ (perm ⟨u,ud⟩)).trans (tallied E _ base).symm,inv ⟨u,ud⟩⟩

theorem existsFirst (sync : M.IsSynchronizing) (onto : Function.Surjective E) (many : ∃p q,E p≠E q)
    (D : ℕ) (perm : ∀u : Window A D,Function.Injective (ret M e c u.val))
    (inv : invariant M e c E D) : ∃w : List A,D<w.length ∧ First M e c E w :=by
  classical
  have base : Function.Injective (c ∘ e):=perm ⟨[],by simp⟩
  obtain ⟨u,z,reset⟩:=sync
  have bad : ¬quiet M e (E ∘ c) E u:=by
    intro ok
    obtain ⟨p,q,diff⟩:=many
    have ex : ∃b : B,b≠E (c z):=by
      by_cases h : E p=E (c z)
      · exact ⟨E q,by rw [←h];exact Ne.symm diff⟩
      · exact ⟨E p,h⟩
    obtain ⟨b,away⟩:=ex
    have zero:=read_empty (ret M e (E ∘ c) u) b (fun i => by simp [ret,row,reset,Function.comp_def,away.symm])
    have mass:=ok.1.trans (tallied E _ base)
    rw [mass] at zero
    obtain ⟨i,ei⟩:=onto b
    have read : tally E b=((univ.filter fun j => E j=b).card : ℚ):=by
      simp [tally,Finsupp.finsetSum_apply,atom,Finsupp.single_apply]
    have pos : 0<(univ.filter fun j => E j=b).card:=card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ei⟩⟩
    rw [read] at zero;exact_mod_cast (Nat.ne_of_gt pos) (by exact_mod_cast zero)
  let lost (n : ℕ):=∃w : List A,w.length=n ∧ ¬quiet M e (E ∘ c) E w
  have existsLoss : ∃n,lost n:=⟨_,u,rfl,bad⟩
  obtain ⟨w,len,broken⟩:=Nat.find_spec existsLoss
  have late : D<w.length:=by by_contra! early;exact broken (shortQuiet M e c E D perm inv w early)
  refine ⟨w,late,broken,?_⟩
  intro h hh;by_contra wrong
  have less:=Nat.find_min' existsLoss (show lost h.length from ⟨h,rfl,wrong⟩)
  omega

theorem bounded (sync : M.IsSynchronizing) (inj : Function.Injective e) (onto : Function.Surjective E)
    (many : ∃p q,E p≠E q) (D : ℕ) (perm : ∀u : Window A D,Function.Injective (ret M e c u.val))
    (inv : invariant M e c E D) :
    ∃w : List A,D<w.length ∧ w.length ≤ Fintype.card Q-Fintype.card I+1 ∧ First M e c E w :=by
  have core : Function.Injective (c ∘ e):=perm ⟨[],by simp⟩
  have all : Function.Surjective (E ∘ c):=by
    intro b;obtain ⟨i,rfl⟩:=onto b;obtain ⟨k,hk⟩:=Finite.injective_iff_surjective.mp core i
    exact ⟨e k,congrArg E hk⟩
  obtain ⟨w,late,first⟩:=existsFirst M e c E sync onto many D perm inv
  exact ⟨w,late,(flagCap M e (E ∘ c) E inj onto all (by omega) w rfl first.2 first.1).1,first⟩

#print axioms existsFirst
#print axioms bounded
end FirstCoarseLoss
