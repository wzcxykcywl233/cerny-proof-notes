import RouteIteration

/-! A two-state kernel orbit and its complement. Each step kills one
survivor from the complement while retaining the same kernel representative. -/
namespace DoublePointPool
open Finset PoolRows
variable {I : Type*} [Fintype I] [DecidableEq I]

def price (d A F k : ℕ) := (d-(k-1))*A+F+A+F+F

theorem reset {α Q : Type*} (M : DFA α Q) (e : I → Q) (K : Finset I) (kc : K.card=2)
    (c b a : I) (cK : c∈K) (bK : b∈K) (aD : a∈Kᶜ) (h z : I → I) (A F : ℕ)
    (hr : Row M e h F) (zr : Row M e z F) (collapse : ∀ i∈K,h i=c)
    (perm : Kᶜ.image h=Kᶜ) (zb : z b∈K) (za : z a∈K)
    (navK : Nav M e K A) (navD : Nav M e Kᶜ A) :
    ∃ g : I → I,Row M e g (RouteIteration.bank (price Kᶜ.card A F) (insert c Kᶜ).card) ∧
      ((insert c Kᶜ).image g).card≤1 := by
  classical
  let D := Kᶜ
  have dc : c∉D := fun x => (mem_compl.mp x) cK
  have one : ({c}:Finset I)⊆K := singleton_subset_iff.mpr cK
  obtain ⟨tau,rt,kt,hb⟩ := navK {c} (singleton_nonempty c) one b bK
  have tb : tau c=b := by simpa [eq_comm] using hb
  have rt' : Row M e tau A := by simpa [kc] using rt
  have back : tau.symm a∈D := by
    apply mem_compl.mpr
    intro hk
    exact (mem_compl.mp aD) (by simpa using (kt _).mpr hk)
  have member : tau.symm a∈D.image h := perm ▸ back
  obtain ⟨a0,za0,ha0⟩ := mem_image.mp member
  have target : tau (h a0)=a := by rw [ha0,tau.apply_symm_apply]
  let Good (X : Finset I) := c∈X ∧ X⊆insert c D
  have step (X : Finset I) (ok : Good X) (k : 2≤X.card) :
      ∃ f : I → I,Row M e f (price D.card A F X.card) ∧ (X.image f).card<X.card ∧ Good (X.image f) := by
    let U := X.erase c
    have uc : U.card=X.card-1 := card_erase_of_mem ok.1
    have non : U.Nonempty := card_pos.mp (by omega)
    have sub : U⊆D := by
      intro i hi
      exact (mem_insert.mp (ok.2 (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
    obtain ⟨p,rp,kp,hit⟩ := navD U non sub a0 za0
    obtain ⟨i,iu,pi⟩ := mem_image.mp hit
    let f := h ∘ z ∘ tau ∘ h ∘ p
    have pc : p c∈K := by by_contra ne;exact dc ((kp c).mp (mem_compl.mpr ne))
    have fc : f c=c := by simp [f,collapse _ pc,tb,collapse _ zb]
    have fi : f i=c := by simp [f,pi,target,collapse _ za]
    obtain ⟨w,wl,act⟩ := comp (comp (comp (comp rp hr) rt') zr) hr
    have ends (x : I) : h x∈insert c D := by
      by_cases hx : x∈K
      · simp [collapse _ hx]
      · apply mem_insert_of_mem
        change h x∈Kᶜ
        rw [←perm]
        exact mem_image_of_mem h (mem_compl.mpr hx)
    refine ⟨f,⟨w,by simpa [price,uc] using wl,act⟩,?_,?_,?_⟩
    · by_contra! ge
      exact (mem_erase.mp iu).1 ((injOn_of_card_image_eq (le_antisymm card_image_le ge)) (mem_erase.mp iu).2 ok.1 (fi.trans fc.symm))
    · exact fc ▸ mem_image_of_mem f ok.1
    · intro y hy;obtain ⟨x,_,rfl⟩ := mem_image.mp hy;exact ends _
  exact RouteIteration.run M e Good _ step _ ⟨mem_insert_self _ _,by rfl⟩

#print axioms reset
end DoublePointPool
