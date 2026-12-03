import UniformPhaseData

/-! Iterate canonical paid partitions. Only balanced, nontrivial,
full-menu invariant partitions require an external coarse witness. -/
namespace CanonicalEpoch
open Finset SaturatedRows CoarsePaid PaidBlockWalk PhysicalOrbitPrice BlockOrbitGraph BlockShellBudget
open UniformPhaseData PaidTowerIteration
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (R : Finset Q)
local notation "inc" => (Subtype.val : R → Q)
local notation "E₀" => PaidPartition.label M inc
variable (c : Q → ↑R)

def Good (D i U : ℕ) :=
  let B:=depth D (Fintype.card Q-R.card) i
  Complete M R U ∨
  (coherent M inc c (E₀ U) B (2^i) ∧ ∀x y,name M inc c (E₀ U) B x=name M inc c (E₀ U) B y)

def Raw (D special : ℕ) := ∀U,¬Complete M R U → (∃k,equalWidth M R U k) →
  invariant M inc c (E₀ U) D → coarseSource M inc (E₀ U) special

theorem sizeCompat (U width : ℕ) (all : ∀b,(block (E₀ U) b).card=width) :
    equalWidth M R U width :=by
  intro p
  rw [←all (E₀ U p)]
  congr 1;ext k
  simp only [block,mem_filter,mem_univ,true_and]
  exact ⟨fun h => Quotient.sound h,fun h => Quotient.exact h⟩

theorem start (D : ℕ) (perms : ∀u : Window A D,Function.Injective (ret M inc c u.val))
    (connected : ∀x y,name M inc c (id : ↑R → ↑R) D x=name M inc c id D y) :
    Good M R c D 0 0 := by
  classical
  right
  have top:=PaidProtectedPackets.coarsen M inc c (id : ↑R → ↑R) (E₀ 0) Function.surjective_id
    Quotient.mk_surjective (fun _ _ eq => congrArg (E₀ 0) eq) D connected
  have one (B : ℕ) : coherent M inc c (E₀ 0) B 1 :=by
    intro i
    exact ⟨{i},by simp,by intro k hk;rw [mem_singleton.mp hk];simp⟩
  refine ⟨by simpa using one _,?_⟩
  have reached:=BlockMenuCutoff.capped M inc c (E₀ 0) Quotient.mk_surjective Subtype.val_injective D 1
    (by decide) (one D) top perms
  dsimp only at reached
  rw [Fintype.card_coe] at reached
  simpa [depth] using reached

theorem endAt (D U : ℕ) (has : R.Nonempty) (good : Good M R c D (R.card+1) U) : Complete M R U := by
  rcases good with finished | ⟨thick,_⟩
  · exact finished
  · obtain ⟨p,hp⟩:=has
    obtain ⟨S,large,_⟩:=thick ⟨p,hp⟩
    have cap:=S.card_le_univ
    change 2^(R.card+1)≤S.card at large
    rw [Fintype.card_coe] at cap
    have pow : ∀n : ℕ,n<2^(n+1):=by
      intro n;induction n with
      | zero => decide
      | succ n ih => rw [pow_succ];omega
    have f:=pow R.card;omega

theorem advance (D special : ℕ) (Dpos : 0<D) (v : List A) (has : R.Nonempty)
    (decoder : ∀q,inc (c q)=M.evalFrom q v) (allow : D+v.length≤ special)
    (perms : ∀u : Window A D,Function.Injective (ret M inc c u.val))
    (raw : Raw M R c D special) (i U : ℕ) (old : Good M R c D i U) :
    ∃m, legal M R (Good M R c D)
      (3*(Fintype.card Q-R.card)+3*R.card*(v.length+1)) special i U m := by
  classical
  obtain ⟨p,hp⟩:=has
  let start : ↑R:=⟨p,hp⟩
  let _ : Nonempty ↑R:=⟨start⟩
  let E:=E₀ U
  let C:=PaidPartition.Class M inc U
  let _ : Fintype C:=Fintype.ofFinite _
  let h:=2^i
  let ex:=Fintype.card Q-R.card
  let B:=depth D ex i
  let J:=B-1
  let a:=Fintype.card C
  let P:=diameter (Fintype.card Q) R.card h a v.length
  let ordinary:=2*(B+v.length)+2*P+(a-1)*(v.length+1)
  have room : B≤D:=min_le_left _ _
  have positive : 0<h:=pow_pos (by decide) _
  have plus : J+1=B:=by have:=depth_pos Dpos ex i;dsimp [J,B];omega
  by_cases done : Complete M R U
  · exact ⟨⟨U,0,h,false⟩,Or.inl done,by simp,le_rfl,by simp,by simp⟩
  obtain ⟨packets,connected⟩:=old.resolve_left done
  have onto : Function.Surjective E:=Quotient.mk_surjective
  have oldPaid (b : C):clique M inc U (block E b):=PaidPhaseAdvance.canonical M inc U b
  have valid (u : Window A B):Function.Injective (ret M inc c u.val):=perms (PhysicalOrbitPrice.up room u)
  have sz:=blockLower M inc c E onto B h packets
  let k:=(block E (E start)).card
  let regular:=∀b : C,(block E b).card=k
  let F:=if regular then special else B+v.length
  have choose : source M inc c E B U F :=by
    by_cases equal : regular
    · rw [show F=special by simp [F,equal]]
      apply fromRaw M inc c E onto D B U special room v decoder allow perms oldPaid
      exact raw U done ⟨k,sizeCompat M R U k equal⟩
    · rw [show F=B+v.length by simp [F,equal]]
      apply Or.inl
      apply UnequalBlockSplit.actual M inc c E onto B v decoder valid connected
      dsimp [regular] at equal
      push Not at equal
      obtain ⟨b,off⟩:=equal
      exact ⟨b,E start,off⟩
  have step:=PaidDoubling.step M inc c E onto Subtype.val_injective J h v decoder positive
    (by rw [plus];exact packets) (by rw [plus];exact connected)
    (by rw [plus];exact valid) U F oldPaid (by change source M inc c E (J+1) U F;rw [plus];exact choose)
  dsimp only at step
  rw [plus,Fintype.card_coe] at step
  obtain ⟨V,_,price,_,_,larger,short⟩:=step
  let B':=depth D ex (i+1)
  have eqDepth : B'=min B (ex/(2*(2*h))+1):=nextDepth D ex i
  have top : B'≤B:=eqDepth ▸ min_le_left _ _
  have nextSize : 2^(i+1)=2*h:=by dsimp [h];rw [pow_succ,Nat.mul_comm]
  have grows : Good M R c D (i+1) V:=by
    right
    refine ⟨?_,by change ∀x y,name M inc c (E₀ V) B' x=name M inc c (E₀ V) B' y;rw [eqDepth];exact short⟩
    intro j
    obtain ⟨T,big,rem⟩:=larger j
    exact ⟨T,nextSize ▸ big,fun s hs => ⟨(rem s hs).1,fun u => (rem s hs).2 (PhysicalOrbitPrice.up top u)⟩⟩
  have num : ordinary*h ≤ 3*ex+3*R.card*(v.length+1):=by
    have ok:=epochCost M inc c E onto B h v.length positive ⟨E start⟩ packets (by rw [Fintype.card_coe];exact min_le_right D (ex/(2*h)+1))
    simpa only [Fintype.card_coe] using ok
  change V≤U+F+2*P+(B+v.length)+(a-1)*(v.length+1) at price
  by_cases equal : regular
  · refine ⟨⟨V,ordinary,k,true⟩,grows,num,sz (E start),?_,fun _ => sizeCompat M R U k equal⟩
    change V≤U+ordinary+special
    dsimp [F] at price;rw [if_pos equal] at price;dsimp [ordinary];omega
  · refine ⟨⟨V,ordinary,h,false⟩,grows,num,le_rfl,?_,by simp⟩
    change V≤U+ordinary+0
    dsimp [F] at price;rw [if_neg equal] at price;dsimp [ordinary];omega

#print axioms advance
end CanonicalEpoch
