import FiveMiddleTables
namespace FiveMiddleExpansion
open WeightedFiveCheck Finset
theorem obtain_budgets {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q)
    (s : Fin 5 → Fin 5) (hs : ¬Function.Injective s)
    (g : List (List Nat)) (hg : g∈listed) (price : Nat)
    (raw : ∀ p∈g, ∃ (σ : Equiv.Perm (Fin 5)) (x : List α),
      (∀ i : Fin 5, p[i.val]! = (σ i).val) ∧
      (∀ i, M.evalFrom (e i) x = e (σ i)) ∧ x.length≤price ∧ p.length=5) :
    ∃ d : Nat → Nat, d 2+d 3≤8 ∧ ∀ T : Finset (Fin 5), T.card=2 ∨ T.card=3 →
      ∃ (v : List α) (σ : Fin 5 → Fin 5),v.length≤d T.card*price ∧
        (∀ i,M.evalFrom (e i) v=e (σ i)) ∧
        T.card < (univ.filter (fun i => σ (s i) ∈ T)).card := by
  classical
  obtain ⟨levels,hlevels,chain,total⟩ := FiveMiddleTables.all_good g hg
  obtain ⟨wi,hwi,hdeg⟩ := degree_index s hs
  obtain ⟨b₂,b₃,hb,h₂,h₃,w₂,w₃⟩ := FiveMiddleTables.extract _ wi hwi total
  let d (k : Nat) := if k=2 then b₂ else b₃
  refine ⟨d,by simpa [d] using hb,?_⟩
  intro T cases'
  obtain ⟨t,hte⟩ := encodable T
  have hsize : subsetSize t.val = T.card := by rw [←size_correct t,hte]
  have budget : d T.card≤levels.length := by
    rcases cases' with h|h
    · simpa [d,h,hlevels] using h₂
    · simpa [d,h,hlevels] using h₃
  have win : (winsRank (seed :: levels)[d T.card]! T.card).testBit wi = true := by
    rcases cases' with h|h
    · simpa [d,h] using w₂
    · simpa [d,h] using w₃
  have bit := rank_sound _ _ _ _ t.isLt hsize win
  have valid (p : List Nat) (hp : p ∈ g) : p.length = 5 := by obtain ⟨_,_,_,_,_,h⟩ := raw p hp; exact h
  obtain ⟨word,hlen,hin,hgood⟩ := chain_sound g valid wi hwi levels chain (d T.card) budget t.val t.isLt bit
  obtain ⟨σ,v,hσ,hv,hcost⟩ := realize_inverse M e g price raw word hin t.val
  refine ⟨v,σ,le_trans hcost (Nat.mul_le_mul_right _ hlen),hv,?_⟩
  let u := word.foldl (fun a p => inv p a) t.val
  have dec (i : Fin 5) : i ∈ decode u ↔ σ i ∈ T := by
    rw [←hte]; simp [decode,u,hσ]
  have ecard : (decode u).card = T.card := by
    have eq : decode u = T.map σ.symm.toEmbedding := by ext i; simp [dec]
    rw [eq,Finset.card_map]
  rw [hdeg] at hgood
  have hu : u < 32 := folded_lt word (fun p hp => valid p (hin p hp)) _ t.isLt
  have ex := (positive_decode s ⟨u,hu⟩).mp hgood
  simpa only [ecard,dec] using ex

#print axioms obtain_budgets
end FiveMiddleExpansion
