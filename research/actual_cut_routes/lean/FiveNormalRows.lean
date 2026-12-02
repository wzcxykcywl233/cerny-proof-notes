import FiveProgramTableTools
/-! Reuse all three of the old inverse layers when their sum is at most nine. -/
namespace FiveNormalRows
open WeightedFiveCheck Finset
theorem normal {α Q : Type*} (M : DFA α Q) (e : Fin 5 → Q) (z : List α) (s : Fin 5 → Fin 5)
    (hz : ∀ i,M.evalFrom (e i) z=e (s i)) (hs : ¬Function.Injective s)
    (g : List (List Nat)) (price : Nat)
    (raw : ∀ p∈g, ∃ (π : Equiv.Perm (Fin 5)) (x : List α),
      (∀ i : Fin 5,p[i.val]! = (π i).val) ∧ (∀ i,M.evalFrom (e i) x=e (π i)) ∧ x.length≤price ∧ p.length=5)
    (levels : List (List Nat)) (hlevels : levels.length=5)
    (chain : (seed::levels).IsChain (fun a b => validStep g a b=true))
    (idx : Fin 125) (hdeg : weights[idx.val]! = degreeList s)
    (good9 : (FiveProgramTableTools.quick (seed::levels)).testBit idx.val=true) :
    ∃ (v : List α) (q : Q),(∀ i,M.evalFrom (e i) v=q) ∧ v.length≤9*price+4*z.length := by
  classical
  let wi := idx.val
  have hwi : wi<125 := idx.isLt
  obtain ⟨b₂,b₃,b₄,hb,h₂,h₃,h₄,w₂,w₃,w₄⟩ := FiveProgramTableTools.counts _ idx good9
  let d (k : Nat) := if k=2 then b₂ else if k=3 then b₃ else b₄
  have rt : ∀ (T : Finset (Fin 5)),2≤T.card → T.card<5 →
      ∃ (v : List α) (σ : Fin 5 → Fin 5),v.length≤d T.card*price ∧
        (∀ i,M.evalFrom (e i) v=e (σ i)) ∧
        T.card < (univ.filter (fun i => σ (s i)∈T)).card := by
    intro T hT hl
    obtain ⟨t,hte⟩ := encodable T
    have hsize : subsetSize t.val = T.card := by rw [← size_correct t,hte]
    have cases' : T.card=2 ∨ T.card=3 ∨ T.card=4 := by omega
    have budget : d T.card ≤ levels.length := by
      rcases cases' with h|h|h
      · simpa [d,h,hlevels] using h₂
      · simpa [d,h,hlevels] using h₃
      · simpa [d,h,hlevels] using h₄
    have win : (winsRank (seed :: levels)[d T.card]! T.card).testBit wi = true := by
      rcases cases' with h|h|h
      · simpa [d,h] using w₂
      · simpa [d,h] using w₃
      · simpa [d,h] using w₄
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
    change good weights[idx.val]! _ = true at hgood
    rw [hdeg] at hgood
    have hu : u < 32 := folded_lt word (fun p hp => valid p (hin p hp)) _ t.isLt
    have ex := (positive_decode s ⟨u,hu⟩).mp hgood
    simpa only [ecard,dec] using ex
  obtain ⟨w,q,hw,wl⟩ := WeightedFive.rank_potential M e z s hz hs (fun k => z.length+d k*price) (by
    intro T lo hi
    obtain ⟨v,σ,vl,move,ex⟩ := rt T lo hi
    refine ⟨z++v,univ.filter (fun i => σ (s i)∈T),by simp;omega,ex,?_⟩
    intro i hi'
    exact ⟨σ (s i),(mem_filter.mp hi').2,by simp [DFA.evalFrom_of_append,hz,move]⟩)
  refine ⟨w,q,hw,?_⟩
  have bound := Nat.mul_le_mul_right price hb
  simp only [Nat.add_mul] at bound
  simp [d] at wl
  omega
#print axioms normal
end FiveNormalRows
