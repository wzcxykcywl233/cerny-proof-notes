import FiveCheapBridge

/-! A simultaneous first exit from a stable color incurs one distinct physical
state per exiting representative at every earlier positive distance. -/
namespace CrossLayerWitness
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3

noncomputable def ball {α Q I : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q)
    (O : Finset I) (k : ℕ) : Finset Q := by
  classical
  exact univ.filter (fun q => ∃ i∈O,∃ v : List α,v.length≤k ∧ M.evalFrom (e i) v=q)

theorem mem_ball {α Q I : Type*} [Fintype Q] (M : DFA α Q) (e : I → Q) (O : Finset I) (k : ℕ) (q : Q) :
    q∈ball M e O k ↔ ∃ i∈O,∃ v : List α,v.length≤k ∧ M.evalFrom (e i) v=q := by
  classical
  simp [ball]

theorem pay {α Q I : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq I] (M : DFA α Q) (e : I → Q) (c : Q → I)
    (ei : Function.Injective e) (O T : Finset I) (sub : T⊆O) (k : ℕ)
    (stable : ∀ v : List α,v.length≤k → ∀ i∈O,c (M.evalFrom (e i) v)∈O)
    (faith : ∀ v : List α,v.length≤k → Function.Injective (fun i => c (M.evalFrom (e i) v)))
    (u : List α) (ul : u.length=k+1) (leave : ∀ i∈T,c (M.evalFrom (e i) u)∉O) :
    O.card+k*T.card≤(univ.filter (fun q : Q => c q∈O)).card := by
  classical
  have grow (j : ℕ) (jk : j<k) : (ball M e O j).card+T.card≤(ball M e O (j+1)).card := by
    let f (i : I) := M.evalFrom (e i) (u.take (j+1))
    have vl : (u.take (j+1)).length≤k := by simp;omega
    have fi : Function.Injective f := fun x y h => faith _ vl (congrArg c h)
    have free : Disjoint (ball M e O j) (T.image f) := by
      apply disjoint_left.mpr
      intro q small next
      obtain ⟨i,hi,rfl⟩ := mem_image.mp next
      obtain ⟨z,hz,w,wl,eq⟩ := (mem_ball _ _ _ _ _).mp small
      have len : (w++u.drop (j+1)).length≤k := by simp;omega
      have ok := stable (w++u.drop (j+1)) len z hz
      rw [DFA.evalFrom_of_append,eq] at ok
      dsimp [f] at ok
      rw [←DFA.evalFrom_of_append,List.take_append_drop] at ok
      exact leave i hi ok
    have incl : ball M e O j ∪ T.image f ⊆ ball M e O (j+1) := by
      intro q h
      rcases mem_union.mp h with old|new
      · obtain ⟨i,hi,v,vl,eq⟩ := (mem_ball _ _ _ _ _).mp old
        exact (mem_ball _ _ _ _ _).mpr ⟨i,hi,v,by omega,eq⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp new
        exact (mem_ball _ _ _ _ _).mpr ⟨i,sub hi,_,List.length_take_le _ _,rfl⟩
    have total := card_le_card incl
    rwa [card_union_of_disjoint free,card_image_of_injective _ fi] at total
  have count (j : ℕ) (jk : j≤k) : O.card+j*T.card≤(ball M e O j).card := by
    induction j with
    | zero =>
      have map : O.image e⊆ball M e O 0 := by
        intro q h;obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        exact (mem_ball _ _ _ _ _).mpr ⟨i,hi,[],by simp,rfl⟩
      simpa [card_image_of_injective _ ei] using card_le_card map
    | succ j ih =>
      have a := ih (by omega)
      have b := grow j (by omega)
      rw [Nat.succ_mul];omega
  have final : ball M e O k⊆univ.filter (fun q : Q => c q∈O) := by
    intro q h
    obtain ⟨i,hi,v,vl,rfl⟩ := (mem_ball _ _ _ _ _).mp h
    exact mem_filter.mpr ⟨mem_univ _,stable v vl i hi⟩
  exact (count k le_rfl).trans (card_le_card final)

#print axioms pay
end CrossLayerWitness
