import BlockShellBudget

/-! If the short menu has k>1 components, every preceding depth has at
least k components. All of them pay h distinct physical states. -/
namespace BlockMenuCutoff
open Finset SaturatedRows PhysicalOrbitLayers PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget
variable {A I Q C : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype Q] [DecidableEq Q]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (E : I → C)

theorem coarsens {k l : ℕ} (le : k≤l) (x y : C) (same : name M e c E k x=name M e c E k y) :
    name M e c E l x=name M e c E l y := by
  have q : Relation.EqvGen (link M e c E k) x y:=Quotient.exact same
  clear same
  induction q with
  | rel p q arc =>
    obtain ⟨u,i,rfl,rfl⟩:=arc
    exact (stable M e c E l (PhysicalOrbitPrice.up le u) i).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k

theorem count_mono {k l : ℕ} (le : k≤l) : count M e c E l ≤ count M e c E k := by
  classical
  let f : Class M e c E k → Class M e c E l := Quotient.lift (name M e c E l)
    (fun x y rel => coarsens M e c E le x y (Quotient.sound rel))
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨x,rfl⟩:=(Quotient.mk_surjective z)
    exact ⟨Quotient.mk _ x,rfl⟩
  exact Nat.card_le_card_of_surjective _ onto

theorem physicalPrefix (inj : Function.Injective e) (k L : ℕ)
    (lower : ∀ j,j<L → k ≤ (shell M e j).card) :
    Fintype.card I+k*L ≤ Fintype.card Q := by
  classical
  have base : near M e 0=core e := by
    ext q;rw [near_iff]
    constructor
    · rintro ⟨i,u,le,rfl⟩
      have h : u=[] := List.length_eq_zero_iff.mp (by omega)
      subst u;exact mem_image_of_mem e (mem_univ _)
    · intro mem;obtain ⟨i,_,rfl⟩:=mem_image.mp mem;exact ⟨i,[],by simp,rfl⟩
  have cover (l : ℕ) (within : l≤L) : Fintype.card I+k*l ≤ (near M e l).card := by
    induction l with
    | zero => simp [base,core,card_image_of_injective _ inj]
    | succ l ih =>
      have prev:=ih (show l≤L by omega)
      have sub : near M e l ⊆ near M e (l+1):=DepthPools.mono _ _ (Nat.le_succ _)
      have ns:=card_le_card sub
      have dif : (shell M e l).card=(near M e (l+1)).card-(near M e l).card:=card_sdiff_of_subset sub
      have layer:=lower l (by omega)
      rw [Nat.mul_succ];omega
  exact (cover L le_rfl).trans (card_le_univ _)

theorem threshold (inj : Function.Injective e) (B h L : ℕ) (coh : coherent M e c E B h)
    (conn : ∀x y,∃v : List (Letter E A B),(table M e c E B).evalFrom x v=y)
    (perms : ∀v : Window A B,Function.Injective (ret M e c v.val)) (many : 1<count M e c E L) :
    Fintype.card I + (h*count M e c E L)*L ≤ Fintype.card Q := by
  apply physicalPrefix M e inj _ L
  intro j jl
  have compare:=count_mono M e c E (show j+1≤L by omega)
  exact (Nat.mul_le_mul_left h compare).trans (layer M e c E B h j coh conn perms (by omega))

theorem cutoff (onto : Function.Surjective E) (inj : Function.Injective e)
    (B h L : ℕ) (positive : 0<h) (coh : coherent M e c E B h)
    (conn : ∀x y,name M e c E B x=name M e c E B y)
    (perms : ∀v : Window A B,Function.Injective (ret M e c v.val))
    (large : (Fintype.card Q-Fintype.card I)/(2*h)<L) :
    ∀x y,name M e c E L x=name M e c E L y := by
  classical
  intro x y
  by_contra different
  let O:=Class M e c E L
  let _ : Fintype O:=Fintype.ofFinite O
  have two : Nontrivial O:=⟨⟨_,_,different⟩⟩
  have many : 1<count M e c E L:=by
    rw [count,Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr two
  have paths (a b : C) : ∃ v : List (Letter E A B),(table M e c E B).evalFrom a v=b := by
    obtain ⟨w,_,hit⟩:=BlockOrbitGraph.fromOrbit M e c E onto B perms a b (conn a b)
    exact ⟨w,hit⟩
  have cap:=threshold M e c E inj B h L coh paths perms many
  have atLeast : 2*h ≤ h*count M e c E L:=by
    rw [Nat.mul_comm 2 h];exact Nat.mul_le_mul_left h many
  have pay:=Nat.mul_le_mul_right L atLeast
  have bound : L*(2*h) ≤ Fintype.card Q-Fintype.card I := by
    rw [Nat.mul_comm];omega
  have ratio:=(Nat.le_div_iff_mul_le (show 0<2*h by omega)).mpr bound
  omega

theorem capped (onto : Function.Surjective E) (inj : Function.Injective e)
    (B h : ℕ) (positive : 0<h) (coh : coherent M e c E B h)
    (conn : ∀x y,name M e c E B x=name M e c E B y)
    (perms : ∀v : Window A B,Function.Injective (ret M e c v.val)) :
    let L:=min B ((Fintype.card Q-Fintype.card I)/(2*h)+1)
    ∀x y,name M e c E L x=name M e c E L y := by
  dsimp only
  by_cases small : B≤(Fintype.card Q-Fintype.card I)/(2*h)+1
  · rw [min_eq_left small];exact conn
  · rw [min_eq_right (by omega : (Fintype.card Q-Fintype.card I)/(2*h)+1≤B)]
    exact cutoff M e c E onto inj B h _ positive coh conn perms (by omega)

#print axioms capped
#print axioms threshold
#print axioms cutoff
end BlockMenuCutoff
