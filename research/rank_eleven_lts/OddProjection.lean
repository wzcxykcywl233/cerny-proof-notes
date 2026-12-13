import LeafHeight
import BadDeletes

/-! A short graph of odd girth g maps to the g-cycle. This proves the
colour coverage needed for every odd palette on at most 2g-3 vertices.
See also Beaudou, Foucaud and Naserasr, Discrete Applied Mathematics
319 (2022), Corollary 5. We follow the direct proof in section 55. -/
namespace LongReturns.OddProjection
open Finset OddCycle TightOdd
variable {I : Type} [DecidableEq I] {R : I → I → Prop} {g : ℕ} {v : ℕ → I}

theorem Ring.outside (h : Ring R g v) (s : ∀ i j,R i j → R j i)
    (X : Finset I) (size : X.card+3≤g) (c : I→Fin 2)
    (ok : ∀ x∈X,∀ y∈X,R x y → c x≠c y) :
    ∃ f : I → Fin g,(∀ x∈X,∀ y∈X,R x y → Adj (f x) (f y)) ∧
      ∀ x∈X,∀ j : Fin g,R x (v j.val) → Adj (f x) j := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases ne : X.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨fun _=>⟨0,by omega⟩,by simp,by simp⟩
    obtain ⟨T,tn,sub,tree,closed⟩:=piece s X ne ok
    have sz:=card_le_card sub
    obtain ⟨f,ff,fv⟩:=h.paintPiece s (by omega : T.card+3≤g) tree
      (fun x hx y hy=>ok x (sub hx) y (sub hy))
    have less : X \ T ⊂ X := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨x,hx⟩:=tn
      exact fun l=>(mem_sdiff.mp (l (sub hx))).2 hx
    obtain ⟨b,bb,bv⟩:=ih _ less (by have :=card_lt_card less; omega)
      (fun x hx y hy=>ok x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
    refine ⟨fun x => if x∈T then f x else b x,?_,?_⟩
    · intro x hx y hy e
      by_cases a : x∈T
      · have d:=closed y hy x a (s _ _ e)
        simp only [if_pos a,if_pos d]
        exact ff x a y d e
      have d : y∉T:=fun l=>a (closed x hx y l e)
      simp only [if_neg a,if_neg d]
      exact bb x (mem_sdiff.mpr ⟨hx,a⟩) y (mem_sdiff.mpr ⟨hy,d⟩) e
    · intro x hx j e
      by_cases a : x∈T
      · simpa only [if_pos a] using fv x a j e
      · simpa only [if_neg a] using bv x (mem_sdiff.mpr ⟨hx,a⟩) j e

theorem projection (s : ∀ i j,R i j → R j i) (ge : 3≤g) (odd : g%2=1)
    (U : Finset I) (sz : U.card+3≤2*g) (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z)
    (C : Finset I) (sub : C⊆U) (eq : C.card=g) (bad : ¬Bicolour R C) :
    ∃ key : I → Fin g,∀ x∈U,∀ y∈U,R x y → Adj (key x) (key y) := by
  classical
  have pos : 0<g:=by omega
  let a : Fin g ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,eq])).symm
  let E (i j : Fin g) := R (a i).val (a j).val
  have sym : ∀ i j,E i j → E j i:=fun _ _=>s _ _
  have low (Z : Finset (Fin g)) (z : Z.card<g) : Bicolour E Z := by
    let b (i : Fin g):=(a i).val
    obtain ⟨c,hc⟩:=small (Z.image b) (lt_of_le_of_lt card_image_le z)
    exact ⟨c ∘ b,fun i hi j hj=>hc _ (mem_image_of_mem b hi) _ (mem_image_of_mem b hj)⟩
  have fail : ¬∃ col : Fin g→Fin 2,∀ i j,E i j → col i≠col j := by
    rintro ⟨c,ok⟩
    apply bad
    refine ⟨fun x=> if h : x∈C then c (a.symm ⟨x,h⟩) else 0,?_⟩
    intro x hx y hy e
    simp only [dif_pos hx,dif_pos hy]
    apply ok
    simpa only [E,Equiv.apply_symm_apply] using e
  obtain ⟨f,go,back⟩:=rigid E E sym sym (fun _ _ p=>p) low fail
  let F:=f.trans a
  let w (i : ℕ):=(F (residue g pos i)).val
  have ring : Ring R g w := by
    refine ⟨odd,?_,?_,fun n l=>noShort R small n l⟩
    · have p : residue g pos g=residue g pos 0:=by apply Fin.ext; simp [residue]
      simp only [w,p]
    · intro i _
      exact go _ _ (residue_adj pos (Or.inl rfl : i+1=i+1 ∨ i+1+1=i))
  let X:=U \ C
  have xc : X.card+3≤g:=by
    have ss:=card_le_card sub
    rw [show X=U \ C from rfl,card_sdiff_of_subset sub]; omega
  obtain ⟨c,ok⟩:=small X (by omega)
  obtain ⟨b,bb,bw⟩:=ring.outside s X xc c ok
  have wF (x : C) : w (F.symm x).val=x.val := by
    have q:=residue_rep pos (F.symm x) (Or.inl rfl)
    simp only [w,q,Equiv.apply_symm_apply]
  refine ⟨fun x=>if h : x∈C then F.symm ⟨x,h⟩ else b x,?_⟩
  intro x hx y hy e
  by_cases xx : x∈C <;> by_cases yy : y∈C
  · simp only [dif_pos xx,dif_pos yy]
    apply back
    change R (F (F.symm ⟨x,xx⟩)).val (F (F.symm ⟨y,yy⟩)).val
    simpa only [Equiv.apply_symm_apply] using e
  · simp only [dif_pos xx,dif_neg yy]
    have q:=bw y (mem_sdiff.mpr ⟨hy,yy⟩) (F.symm ⟨x,xx⟩) (by rw [wF]; exact s x y e)
    unfold Adj at q ⊢
    tauto
  · simp only [dif_neg xx,dif_pos yy]
    exact bw x (mem_sdiff.mpr ⟨hx,xx⟩) _ (by rw [wF];exact e)
  · simp only [dif_neg xx,dif_neg yy]
    exact bb x (mem_sdiff.mpr ⟨hx,xx⟩) y (mem_sdiff.mpr ⟨hy,yy⟩) e

theorem rainbow (s : ∀ i j,R i j → R j i) (ge : 3≤g) (odd : g%2=1)
    (U : Finset I) (sz : U.card+3≤2*g) (small : ∀ Z : Finset I,Z.card<g → Bicolour R Z) :
    ∃ key : I→Fin g,∀ Z : Finset I,Z⊆U → Z.card≤g →
      ¬Bicolour R Z → ∀ j,∃ x∈Z,key x=j := by
  classical
  by_cases fail : ∃ C : Finset I,C⊆U ∧ C.card≤g ∧ ¬Bicolour R C
  swap
  · exact ⟨fun _=>⟨0,by omega⟩,fun Z sub z b=>(fail ⟨Z,sub,z,b⟩).elim⟩
  obtain ⟨C,sub,z,b⟩:=fail
  have eq : C.card=g:=le_antisymm z (by by_contra! lt; exact b (small C lt))
  obtain ⟨key,ok⟩:=projection s ge odd U sz small C sub eq b
  refine ⟨key,?_⟩
  intro Z inc _ bad j
  by_contra! missing
  apply bad
  let col (x : I) : Fin 2:=⟨(if (key x).val<j.val then (key x).val+g else (key x).val)%2,by omega⟩
  refine ⟨col,?_⟩
  intro x hx y hy e same
  have l : (key x).val≠j.val:=fun h=>missing x hx (Fin.ext h)
  have r : (key y).val≠j.val:=fun h=>missing y hy (Fin.ext h)
  have q:=ok x (inc hx) y (inc hy) e
  have d:=congrArg Fin.val same
  simp only [col] at d
  unfold Adj at q
  split_ifs at d <;> omega

#print axioms projection
#print axioms rainbow
end LongReturns.OddProjection
