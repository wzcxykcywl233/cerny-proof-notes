import SaturatedRows
/-! Restricting a genuine root to arbitrary scalar coordinates loses
at most one orientation bit once its absolute support is known. -/
namespace SignedProbeMask
open Finset SaturatedRows
variable {I X : Type*}
theorem signs [DecidableEq I] (i j b : I) :
    (atom i-atom j : Row I) b=0 ∨ (atom i-atom j : Row I) b=1 ∨ (atom i-atom j : Row I) b = -1 :=by
  simp only [Finsupp.sub_apply,atom,Finsupp.single_apply]
  split_ifs <;> norm_num

theorem opposite [DecidableEq I] (i j b d : I) (ne : b≠d)
    (one : (atom i-atom j : Row I) b≠0) (two : (atom i-atom j : Row I) d≠0) :
    (atom i-atom j : Row I) d= -((atom i-atom j : Row I) b) :=by
  simp only [Finsupp.sub_apply,atom,Finsupp.single_apply] at *
  split_ifs at * <;> simp_all

noncomputable def tag (t : Finset I) (v : I → ℚ) : Finset I × Bool := by
  classical
  let mask:=t.filter fun b => v b≠0
  exact (mask,if h : mask.Nonempty then decide (0<v h.choose) else false)

theorem count (t : Finset I) (S : Finset X) (v : X → I → ℚ)
    (root : ∀x∈S,∃ i j : I,∀b,v x b=(atom i-atom j : Row I) b)
    (existsHit : ∀x∈S,∃b∈t,v x b≠0)
    (separates : ∀x∈S,∀y∈S,(∀b∈t,v x b=v y b) → x=y) :
    S.card ≤ 2*(2^t.card-1) :=by
  classical
  let m (x : X):=t.filter fun b => v x b≠0
  have nonempty (x : X) (hx : x∈S) : (m x).Nonempty:=by
    obtain ⟨b,hb,hit⟩:=existsHit x hx
    exact ⟨b,mem_filter.mpr ⟨hb,hit⟩⟩
  have inj : Set.InjOn (fun x => tag t (v x)) S:=by
    intro x hx y hy eq
    have masks : m x=m y:=congrArg Prod.fst eq
    let b:=(nonempty x hx).choose
    have hb : b∈m x:=(nonempty x hx).choose_spec
    have hb' : b∈m y:=masks ▸ hb
    have sx:=congrArg Prod.snd eq
    change (if h : (m x).Nonempty then decide (0<v x h.choose) else false)=
      (if h : (m y).Nonempty then decide (0<v y h.choose) else false) at sx
    rw [dif_pos (nonempty x hx),dif_pos (nonempty y hy)] at sx
    have pick : (nonempty x hx).choose=(nonempty y hy).choose:=by
      congr 1;exact funext (fun z => propext (by rw [masks]))
    change decide (0<v x b)=_ at sx
    rw [←pick] at sx
    obtain ⟨p,q,rx⟩:=root x hx
    obtain ⟨p',q',ry⟩:=root y hy
    have getSign (z : X) (p q : I) (r : ∀i,v z i=(atom p-atom q : Row I) i) (nz : v z b≠0) :
        v z b=1 ∨ v z b = -1 :=by
      rcases signs p q b with h | h | h <;> rw [←r] at h <;> tauto
    have a:=getSign x p q rx (mem_filter.mp hb).2
    have d:=getSign y p' q' ry (mem_filter.mp hb').2
    have pm : v x b=v y b:=by
      change decide (0<v x b)=decide (0<v y b) at sx
      rcases a with a|a <;> rcases d with d|d <;> simp_all <;> norm_num at sx
    apply separates x hx y hy
    intro z hz
    by_cases off : v x z=0
    · have eq0 : v y z=0:=by
        by_contra h
        have hm : z∈m y:=mem_filter.mpr ⟨hz,h⟩
        rw [←masks] at hm;exact (mem_filter.mp hm).2 off
      rw [off,eq0]
    · by_cases atB : b=z
      · exact atB ▸ pm
      have hz' : z∈m y:=masks ▸ mem_filter.mpr ⟨hz,off⟩
      have xx:=opposite p q b z atB (by rw [←rx];exact (mem_filter.mp hb).2) (by rwa [←rx])
      have yy:=opposite p' q' b z atB (by rw [←ry];exact (mem_filter.mp hb').2) (by rw [←ry];exact (mem_filter.mp hz').2)
      rw [←rx,←rx] at xx;rw [←ry,←ry] at yy
      rw [xx,yy,pm]
  let palette:=(t.powerset.erase ∅) ×ˢ (univ : Finset Bool)
  have sub : S.image (fun x => tag t (v x))⊆palette:=by
    intro q h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    exact mem_product.mpr ⟨mem_erase.mpr ⟨(nonempty x hx).ne_empty,mem_powerset.mpr (filter_subset ..)⟩,mem_univ _⟩
  have card:=card_le_card sub
  rw [card_image_of_injOn inj] at card
  simpa [palette,card_erase_of_mem,Finset.empty_subset,Nat.mul_comm] using card

#print axioms count
end SignedProbeMask
