import ThreeCells

/-! When two labels are fixed at the smaller radius, the third short
orbit covers precisely the other nine labels. -/
namespace LongReturns.Window55
open Finset OrbitWindow SplitWindow SaturatedRows
variable {α Q : Type} [Fintype Q] [DecidableEq Q]

theorem nineCell (M : DFA α Q) (reach : ∀ x y : Q,∃ w : List α,M.evalFrom x w=y)
    (e : Fin 11 → Q) (c : Q → Fin 11) (ei : Function.Injective e) (onto : Function.Surjective c)
    (l k : ℕ) (lk : l≤k) (size : Fintype.card Q<11+3*k+l)
    (perm : ∀ u : List α,u.length≤k → Function.Injective (ret M e c u))
    (multi : ¬Two M e c k k)
    (x y : Fin 11) (ne : x≠y)
    (fx : ∀ u : List α,u.length≤l → ret M e c u x=x)
    (fy : ∀ u : List α,u.length≤l → ret M e c u y=y) :
    Cell M e c l ({x,y} : Finset (Fin 11))ᶜ := by
  have fixed (p : Fin 11) (hp : ∀ u : List α,u.length≤l → ret M e c u p=p)
      (U : Finset (Fin 11)) (cell : Cell M e c l U) (pu : p∈U)
      (i : Fin 11) (hi : i∈U) : i=p := by
    obtain ⟨w,rfl⟩ := cell.2.2.2 p pu i hi
    induction w with
    | nil => rfl
    | cons g w ih =>
      have stay : (action M e c l).step p g=p := hp _ g.property
      rw [DFA.evalFrom_cons,stay]
      exact ih (by rwa [DFA.evalFrom_cons,stay] at hi)
  obtain ⟨A,B,C,ca,cb,cc,cover,_,_⟩ := threeCells M reach e c ei onto l k lk size perm multi
  obtain ⟨D,E,cd,ce,rest⟩ : ∃ D E : Finset (Fin 11),
      Cell M e c l D ∧ Cell M e c l E ∧ (∀ i,i=x ∨ i∈D ∨ i∈E) := by
    rcases cover x with xa|xb|xc
    · refine ⟨B,C,cb,cc,fun i => ?_⟩
      exact (cover i).imp_left (fixed x fx _ ca xa i)
    · refine ⟨A,C,ca,cc,fun i => ?_⟩
      rcases cover i with a|b|c'
      · exact Or.inr (Or.inl a)
      · exact Or.inl (fixed x fx _ cb xb i b)
      · exact Or.inr (Or.inr c')
    · refine ⟨A,B,ca,cb,fun i => ?_⟩
      rcases cover i with a|b|c'
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr b)
      · exact Or.inl (fixed x fx _ cc xc i c')
  obtain ⟨F,cf,other⟩ : ∃ F : Finset (Fin 11),
      Cell M e c l F ∧ (∀ i,i=x ∨ i=y ∨ i∈F) := by
    rcases rest y with h|yd|ye
    · exact (ne h.symm).elim
    · exact ⟨E,ce,fun i => (rest i).imp_right (fun h => h.imp_left (fixed y fy _ cd yd i))⟩
    · refine ⟨D,cd,fun i => ?_⟩
      rcases rest i with a|b|c'
      · exact Or.inl a
      · exact Or.inr (Or.inr b)
      · exact Or.inr (Or.inl (fixed y fy _ ce ye i c'))
  let V : Finset (Fin 11) := ({x,y} : Finset (Fin 11))ᶜ
  have sub : V⊆F := by
    intro i hi
    simp only [V,mem_compl,mem_insert,mem_singleton,not_or] at hi
    exact ((other i).resolve_left hi.1).resolve_left hi.2
  obtain ⟨z,hz⟩ : V.Nonempty := card_pos.mp (by
    rw [show V=({x,y} : Finset (Fin 11))ᶜ from rfl,card_compl,Fintype.card_fin,card_pair ne]
    decide)
  have zf := sub hz
  simp only [V,mem_compl,mem_insert,mem_singleton,not_or] at hz
  have eq : F=V := by
    apply Subset.antisymm _ sub
    intro i hi
    simp only [V,mem_compl,mem_insert,mem_singleton,not_or]
    exact ⟨fun ex => hz.1 (fixed x fx F cf (ex ▸ hi) z zf),
      fun ey => hz.2 (fixed y fy F cf (ey ▸ hi) z zf)⟩
  rw [eq] at cf
  exact cf

#print axioms nineCell
end LongReturns.Window55
