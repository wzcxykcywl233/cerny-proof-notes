import TwoWords

/-! A weighted test on 2k+4 labels. Each exceptional image has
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

#print axioms weighted56
end LongReturns.Seven56
