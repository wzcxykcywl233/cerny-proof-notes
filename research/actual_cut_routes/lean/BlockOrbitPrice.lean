import BlockOrbitGraph
namespace BlockOrbitPrice
open Finset SaturatedRows MarkedPrices PhysicalOrbitPrice BlockOrbitGraph
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem edgeBill {J : ℕ} (w : List (Letter E A (J+1))) (t : ℕ) :
    cost (fun u : Letter E A (J+1) => t+u.1.val.length) w ≤
      w.length*(t+1)+ ∑ s ∈ range J,w.countP (fun u => decide (s+1 < u.1.val.length)) := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have hu:=PhysicalOrbitPrice.extra u.1 t
    simp only [cost_cons,List.length_cons,Nat.succ_mul,List.countP_cons]
    simp only [decide_eq_true_eq,Finset.sum_add_distrib] at *
    omega

theorem fromBudget (onto : Function.Surjective E) (J t cap : ℕ)
    (supply : (∑ j ∈ range J,(count M e c E (j+1)-1)) ≤ cap) (one : ∀ w : Window A (J+1),Function.Injective (ret M e c w.val))
    (x y : C) (xy : name M e c E (J+1) x=name M e c E (J+1) y) :
    ∃ w : List (Letter E A (J+1)),(table M e c E (J+1)).evalFrom x w=y ∧
      cost (fun u : Letter E A (J+1) => t+u.1.val.length) w≤
        (Fintype.card C-1)*(t+1)+cap := by
  classical
  let R:=Fintype.card C
  have pos : 0<R:=Fintype.card_pos_iff.mpr ⟨x⟩
  let N:=table M e c E (J+1)
  let p (u : Letter E A (J+1)):=(R+1)^u.1.val.length
  obtain ⟨v,_,hv⟩:=BlockOrbitGraph.fromOrbit M e c E onto (J+1) one x y xy
  obtain ⟨w,hit,minim⟩:=choose N p x y ⟨v,hv⟩
  have sz:=MarkedPrices.charge N id (fun _ => true) p 1
    (fun _ _ => Nat.one_le_pow _ _ (by omega))
    (fun a b eq => ⟨[],eq,by simp⟩) x w minim
  have lt : w.length<R := by simpa [R] using sz
  have len : w.length≤R-1 := by omega
  have each (s : ℕ) (hs : s∈range J) :
      w.countP (fun u => decide (s+1 < u.1.val.length)) ≤ count M e c E (s+1)-1 := by
    let j:=s+1
    have hj : j≤J+1 := by have hh:=mem_range.mp hs;omega
    let O:=Class M e c E j
    let _ : Fintype O:=Fintype.ofFinite O
    have hcount : count M e c E j=Fintype.card O:=Nat.card_eq_fintype_card
    have low (a b : C) (same : name M e c E j a=name M e c E j b) :
        ∃ v : List (Letter E A (J+1)),N.evalFrom a v=b ∧ cost p v<(R+1)^(j+1) := by
      obtain ⟨v,vl,vh⟩:=BlockOrbitGraph.fromOrbit M e c E onto j (fun u => one (PhysicalOrbitPrice.up hj u)) a b same
      refine ⟨v.map (BlockOrbitGraph.up E hj),(BlockOrbitGraph.widen M e c E hj v a).trans vh,?_⟩
      have bnd:=boundedCost p (v.map (BlockOrbitGraph.up E hj)) ((R+1)^j) (by
        intro z hz
        obtain ⟨u,_,rfl⟩:=List.mem_map.mp hz
        exact Nat.pow_le_pow_right (by omega) u.1.property)
      rw [List.length_map] at bnd
      have vsmall : v.length < R+1 := by change v.length≤R-1 at vl;omega
      have large:=Nat.mul_lt_mul_of_pos_right vsmall (show 0<(R+1)^j from pow_pos (by omega) _)
      rw [pow_succ,Nat.mul_comm ((R+1)^j) (R+1)]
      exact bnd.trans_lt large
    have tr:=MarkedPrices.charge N (name M e c E j) (fun u => decide (j<u.1.val.length)) p ((R+1)^(j+1))
      (fun u hu => Nat.pow_le_pow_right (by omega) (by simpa using hu)) low x w minim
    change w.countP (fun u => decide (j < u.1.val.length)) ≤ count M e c E j-1
    change w.countP _ +1 ≤ Fintype.card O at tr
    omega
  have sum:=sum_le_sum each
  
  have total:=edgeBill E w t
  have cheap:=Nat.mul_le_mul_right (t+1) len
  refine ⟨w,hit,?_⟩
  change w.length*(t+1)≤(Fintype.card C-1)*(t+1) at cheap
  omega


#print axioms fromBudget
end BlockOrbitPrice
