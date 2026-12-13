import FourPair

/-! Seven steps suffice for the small product cases. Select a pivot
whose larger products can only have sizes 3 by 4 or 5 by 2. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
variable {α Q : Type}

def Costs7 (a b c d : ℕ) :=
  (Nat.Coprime a b ∧ a*b≤8 ∧ c≤8 ∧ d≤8) ∨
  (a=3 ∧ b=4 ∧ c=2 ∧ d=2) ∨
  (a=5 ∧ b=2 ∧ c=2 ∧ d=2)

private def Pivot (a b c d : ℕ) :=
  (a=1 ∧ b≤8 ∧ c≤8 ∧ d≤8) ∨ (a=2 ∧ b=3 ∧ c=3 ∧ d=3) ∨
  (a=3 ∧ b=2 ∧ c=4 ∧ d=2) ∨ (a=3 ∧ b=4 ∧ c=2 ∧ d=2) ∨
  (a=3 ∧ b=2 ∧ c=2 ∧ d=4) ∨ (a=5 ∧ b=2 ∧ c=2 ∧ d=2)

set_option maxHeartbeats 1600000 in
private theorem select (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (size : a+b+c+d=11) :
    Pivot a b c d ∨ Pivot b a c d ∨ Pivot c a b d ∨ Pivot d a b c := by
  by_cases xa : a=1
  · left;left; omega
  by_cases xb : b=1
  · right;left;left;omega
  by_cases xc : c=1
  · right;right;left;left;omega
  by_cases xd : d=1
  · right;right;right;left;omega
  have rule (p q r s : ℕ) (pu : 2≤p) (qu : 2≤q) (ru : 2≤r) (su : 2 ≤ s)
      (n : p+q+r+s=11) (x : p%2≠q%2) (y : p%2≠r%2) (z : p%2≠s%2) :
      Pivot p q r s := by
    by_cases b2 : p=2
    · right;left;omega
    by_cases b5 : p=5
    · right;right;right;right;right;omega
    have s3 : p=3:=by omega
    by_cases b4 : q=4
    · right;right;right;left;omega
    by_cases c4 : r=4
    · right;right;left;omega
    right;right;right;right;left;omega
  have single : (a%2≠b%2 ∧ a%2≠c%2 ∧ a%2≠d%2) ∨
      (b%2≠a%2 ∧ b%2≠c%2 ∧ b%2≠d%2) ∨
      (c%2≠a%2 ∧ c%2≠b%2 ∧ c%2≠d%2) ∨
      (d%2≠a%2 ∧ d%2≠b%2 ∧ d%2≠c%2) := by omega
  rcases single with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact Or.inl (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r)
  · exact Or.inr (Or.inl (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r))
  · exact Or.inr (Or.inr (Or.inl (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r)))
  · exact Or.inr (Or.inr (Or.inr (rule _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) p q r)))

private theorem chooseCost {a b c d : ℕ} (p : Pivot a b c d) :
    Costs7 a b c d ∧ Costs7 a c b d ∧ Costs7 a d b c := by
  rcases p with ⟨rfl,hb,hc,hd⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨Or.inl ⟨by simp,by simpa using hb,hc,hd⟩,Or.inl ⟨by simp,by simpa using hc,hb,hd⟩,
      Or.inl ⟨by simp,by simpa using hd,hb,hc⟩⟩
  all_goals unfold Costs7;decide

private def Found7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (R : I → I → Prop) : Prop :=
  ∃ A B C D : Finset I, Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧
      Costs7 A.card B.card C.card D.card ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A C ∧ Disjoint B C

private theorem first7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (bd : Disjoint B D)
    (R : I → I → Prop)
    (cut : ∀ X : Finset I,X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j)
    (p : Pivot A.card B.card C.card D.card) : Found7 M e c l R := by
  have good:=chooseCost p
  obtain ⟨i,hi,j,hj,r⟩:=cut _ ca.1 ca.2.1
  rcases (cover j).resolve_left hj with b|z|d
  · exact ⟨A,B,C,D,ca,cb,cc,cd,cover,good.1,⟨i,hi,j,b,r⟩,ac,bc⟩
  · exact ⟨A,C,B,D,ca,cc,cb,cd,fun x => by have := cover x;tauto,
      good.2.1,⟨i,hi,j,z,r⟩,ab,bc.symm⟩
  · exact ⟨A,D,B,C,ca,cd,cb,cc,fun x => by have := cover x;tauto,
      good.2.2,⟨i,hi,j,d,r⟩,ab,bd.symm⟩

theorem reorder7 (M : DFA α Q) (e : I → Q) (c : Q → I) (l : ℕ)
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) (total : A.card+B.card+C.card+D.card=11)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (_cd' : Disjoint C D)
    (R : I → I → Prop)
    (cut : ∀ X : Finset I,X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,R i j) :
    ∃ A B C D : Finset I, Cell M e c l A ∧ Cell M e c l B ∧ Cell M e c l C ∧
      Cell M e c l D ∧ (∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D) ∧
      Costs7 A.card B.card C.card D.card ∧ (∃ i∈A,∃ j∈B,R i j) ∧
      Disjoint A C ∧ Disjoint B C := by
  rcases select _ _ _ _ (card_pos.mpr ca.1) (card_pos.mpr cb.1)
    (card_pos.mpr cc.1) (card_pos.mpr cd.1) total with p|p|p|p
  · exact first7 M e c l A B C D ca cb cc cd cover ab ac bc bd R cut p
  · exact first7 M e c l B A C D cb ca cc cd (fun x => by have := cover x;tauto)
      ab.symm bc ac ad R cut p
  · exact first7 M e c l C A B D cc ca cb cd (fun x => by have := cover x;tauto)
      ac.symm bc.symm ab ad R cut p
  · exact first7 M e c l D A B C cd ca cb cc (fun x => by have := cover x;tauto)
      ad.symm bd.symm ab ac R cut p

#print axioms reorder7
end LongReturns.Window55
