import ThreeCells

/-! Choose a cell whose cardinality is coprime to the cardinalities
of all three others. Every edge leaving this cell has a cheap orbit. -/
namespace LongReturns.Window55
open Finset
variable {α Q : Type}

private def Good (a b : ℕ) := Nat.Coprime a b ∧ a*b≤12

private theorem parityCost (a b : ℕ) (xa : 2≤a) (xb : 2≤b) (size : a+b≤7)
    (par : a%2 ≠ b%2) : Good a b := by
  have few : (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨ (a=2 ∧ b=5) ∨
      (a=5 ∧ b=2) ∨ (a=3 ∧ b=4) ∨ (a=4 ∧ b=3) := by omega
  rcases few with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold Good <;> decide

private theorem pivot (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (size : a+b+c+d=11) :
    (Good a b ∧ Good a c ∧ Good a d) ∨
    (Good b a ∧ Good b c ∧ Good b d) ∨
    (Good c a ∧ Good c b ∧ Good c d) ∨
    (Good d a ∧ Good d b ∧ Good d c) := by
  have one (n : ℕ) (h : n≤12) : Good 1 n := by simpa [Good] using h
  by_cases xa : a=1
  · subst a; exact Or.inl ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩
  by_cases xb : b=1
  · subst b; exact Or.inr (Or.inl ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩)
  by_cases xc : c=1
  · subst c; exact Or.inr (Or.inr (Or.inl ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩))
  by_cases xd : d=1
  · subst d; exact Or.inr (Or.inr (Or.inr ⟨one _ (by omega),one _ (by omega),one _ (by omega)⟩))
  have single : (a%2≠b%2 ∧ a%2≠c%2 ∧ a%2≠d%2) ∨
      (b%2≠a%2 ∧ b%2≠c%2 ∧ b%2≠d%2) ∨
      (c%2≠a%2 ∧ c%2≠b%2 ∧ c%2≠d%2) ∨
      (d%2≠a%2 ∧ d%2≠b%2 ∧ d%2≠c%2) := by omega
  rcases single with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · left
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩
  · right;left
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩
  · right;right;left
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩
  · right;right;right
    exact ⟨parityCost _ _ (by omega) (by omega) (by omega) p,
      parityCost _ _ (by omega) (by omega) (by omega) q,
      parityCost _ _ (by omega) (by omega) (by omega) r⟩

private def Found (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (R : Fin 11 → Fin 11 → Prop) : Prop :=
  ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ Nat.Coprime A.card B.card ∧
      A.card*B.card≤12 ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D

private theorem startAt (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (A B C D : Finset (Fin 11)) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd' : Disjoint C D)
    (R : Fin 11 → Fin 11 → Prop)
    (cut : ∀ X : Finset (Fin 11),X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j)
    (good : Good A.card B.card ∧ Good A.card C.card ∧ Good A.card D.card) :
    Found M e c l R := by
  obtain ⟨i,hi,j,hj,r⟩:=cut _ ca.1 ca.2.1
  rcases (cover j).resolve_left hj with b|z|d
  · exact ⟨A,B,C,D,ca,cb,cc,cd,cover,good.1.1,good.1.2,⟨i,hi,j,b,r⟩,ab,ac,ad,bc,bd,cd'⟩
  · exact ⟨A,C,B,D,ca,cc,cb,cd,fun x => by have := cover x;tauto,
      good.2.1.1,good.2.1.2,⟨i,hi,j,z,r⟩,ac,ab,ad,bc.symm,cd',bd⟩
  · exact ⟨A,D,B,C,ca,cd,cb,cc,fun x => by have := cover x;tauto,
      good.2.2.1,good.2.2.2,⟨i,hi,j,d,r⟩,ad,ab,ac,bd.symm,cd'.symm,bc⟩

theorem fourCross (M : DFA α Q) (e : Fin 11 → Q) (c : Q → Fin 11) (l : ℕ)
    (A B C D : Finset (Fin 11)) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) (total : A.card+B.card+C.card+D.card=11)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd' : Disjoint C D)
    (R : Fin 11 → Fin 11 → Prop)
    (cut : ∀ X : Finset (Fin 11),X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j) :
    ∃ A B C D : Finset (Fin 11), Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧ Nat.Coprime A.card B.card ∧
      A.card*B.card≤12 ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D := by
  rcases pivot _ _ _ _ (card_pos.mpr ca.1) (card_pos.mpr cb.1)
    (card_pos.mpr cc.1) (card_pos.mpr cd.1) total with p|p|p|p
  · exact startAt M e c l A B C D ca cb cc cd cover ab ac ad bc bd cd' R cut p
  · exact startAt M e c l B A C D cb ca cc cd (fun x => by have := cover x;tauto)
      ab.symm bc bd ac ad cd' R cut p
  · exact startAt M e c l C A B D cc ca cb cd (fun x => by have := cover x;tauto)
      ac.symm bc.symm cd' ab ad bd R cut p
  · exact startAt M e c l D A B C cd ca cb cc (fun x => by have := cover x;tauto)
      ad.symm bd.symm cd'.symm ab ac bc R cut p
#print axioms fourCross
end LongReturns.Window55
