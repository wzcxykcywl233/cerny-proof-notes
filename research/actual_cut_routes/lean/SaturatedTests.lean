import SaturatedLayers

/-! A loss of h layers from maximum depth allows only h+j independent
physical tests of all words of length at most j. The selected binary
letter/target tests work simultaneously in every physical fibre and
over arbitrary, possibly infinite, alphabets. -/
namespace SaturatedTests
open Module Finset SaturatedRows SaturatedLayers
variable {F V P : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

theorem chooseTests (K H : Submodule F V) (hk : H≤K) (test : P → V →ₗ[F] F) (hidden : ∀ p,H≤(test p).ker) :
    ∃ ps : List P,ps.length+finrank F H≤finrank F K ∧
      ∀ x∈K,(∀ p∈ps,test p x=0) → ∀ p,test p x=0 := by
  have loop (d : ℕ) : ∀ W : Submodule F V,H≤W → finrank F W=d → ∃ ps : List P,
      ps.length+finrank F H≤finrank F W ∧ ∀ x∈W,(∀ p∈ps,test p x=0) → ∀ p,test p x=0 := by
    induction d using Nat.strong_induction_on with
    | h d prev =>
      intro W small dim
      by_cases done : ∀ p,W≤(test p).ker
      · exact ⟨[],by simpa using Submodule.finrank_mono small,fun x hx _ p => done p hx⟩
      push Not at done;obtain ⟨p,picks⟩:=done
      let U:=W ⊓ (test p).ker
      have hu : H≤U := le_inf small (hidden p)
      have lt : U<W := lt_of_le_not_ge inf_le_left (fun h => picks (h.trans inf_le_right))
      have dd:=Submodule.finrank_lt_finrank_of_lt lt
      obtain ⟨ps,cheap,read⟩:=prev _ (by omega) U hu rfl
      refine ⟨p::ps,by simp;omega,?_⟩
      intro x xw out;apply read x ⟨xw,out p (by simp)⟩
      exact fun q hq => out q (List.mem_cons_of_mem _ hq)
  exact loop _ K hk rfl

variable {I Q α : Type*} [Fintype I] [Fintype Q] [DecidableEq I]
abbrev Test (α I : Type*) (j : ℕ) := {w : List α // w.length≤j} × I
noncomputable def observe (M : DFA α Q) (c : Q → I) {j : ℕ} (p : Test α I j) : Row Q →ₗ[ℚ] ℚ :=
  (Finsupp.lapply p.2).comp (push (fun q => c (M.evalFrom q p.1.val)))

theorem hidden (M : DFA α Q) (e : I → Q) (c : Q → I) (d j : ℕ) (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w))
    (jd : j≤d) (p : Test α I j) : level M e (d-j)≤(observe M c p).ker := by
  apply Submodule.span_le.mpr;rintro _ ⟨u,ul,rfl⟩
  let z:=p.1.val
  have zl : z.length≤j:=p.1.property
  let f:=fun q => c (M.evalFrom q z)
  have after : ret M e f u=ret M e c (u++z) := by funext i;simp [ret,row,f,DFA.evalFrom_of_append]
  have base : f ∘ e=ret M e c z := rfl
  have all : push f (diff M e u)=0 := by
    rw [projected,after,base,bij (short _ (by simp;omega)),bij (short _ (by omega)),sub_self]
  change (push f (diff M e u)) p.2=0
  rw [all];rfl

theorem sparse (M : DFA α Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c) (d j : ℕ)
    (short : ∀ w : List α,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List α,¬Function.Injective (ret M e c w)) (jd : j≤d) :
    ∃ ps : List (Test α I j),ps.length+(d-j)≤Fintype.card Q-Fintype.card I ∧
      ∀ q z,c q=c z →
      (∀ p∈ps,(c (M.evalFrom q p.1.val)=p.2 ↔ c (M.evalFrom z p.1.val)=p.2)) →
      ∀ w : List α,w.length≤j → c (M.evalFrom q w)=c (M.evalFrom z w) := by
  classical
  obtain ⟨within,grow⟩:=SaturatedLayers.strict M e c d short late
  have dim (i : ℕ) (hi : i≤d) : i≤finrank ℚ (level M e i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have a:=ih (by omega);have b:=Submodule.finrank_lt_finrank_of_lt (grow i (by omega));omega
  obtain ⟨ps,small,read⟩:=chooseTests (push c).ker (level M e (d-j)) ((mono M e (Nat.sub_le _ _)).trans within)
    (observe M c (j:=j)) (hidden M e c d j short jd)
  rw [ker_size c onto] at small
  refine ⟨ps,by have a:=dim (d-j) (Nat.sub_le _ _);omega,?_⟩
  intro q z eq probes w len
  have pair : atom q-atom z∈(push c).ker := by rw [LinearMap.mem_ker,map_sub,push_atom,push_atom,eq,sub_self]
  have atTest (p : Test α I j) : observe M c p (atom q-atom z)=0 ↔
      (c (M.evalFrom q p.1.val)=p.2 ↔ c (M.evalFrom z p.1.val)=p.2) := by
    change ((push (fun x => c (M.evalFrom x p.1.val)) (atom q-atom z)) p.2=0) ↔ _
    rw [map_sub,push_atom,push_atom,Finsupp.sub_apply]
    simp only [atom,Finsupp.single_apply]
    split <;> split <;> simp_all
  let p : Test α I j:=(⟨w,len⟩,c (M.evalFrom q w))
  have h:=read _ pair (fun t ht => (atTest t).mpr (probes t ht)) p
  exact ((atTest p).mp h).mp rfl |>.symm

#print axioms chooseTests
#print axioms sparse
end SaturatedTests
