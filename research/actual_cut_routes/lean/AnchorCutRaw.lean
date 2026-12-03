import AnchorPhysical
import AnchorCut
/-! A positive cut for every proper cell slice yields a complete
physical route. The moving invariant is positivity of the actual
entrance mass of the current target; there is no fixed anchor. -/
namespace AnchorCutRaw
open Finset AnchorPhysical AnchorCut
open scoped Classical
variable {A Q H J : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype J]
variable (M : DFA A Q) (P : J × H ≃ Q) (i₀ : J) (color : Q → H)

def drift (x : H) : ℤ := (mass P color x : ℤ)-Fintype.card J

theorem total (inside : ∀q,color q≠0) : score (drift P color) (core (0:H))=Fintype.card J:=by
  classical
  let f (i : J) (x : H):=color (P (i,x))
  have whole (i : J) : AnchorWeight.slice f (core 0) i=univ:=by
    ext x;simpa [AnchorWeight.slice,core,f] using inside (P (i,x))
  have sum:=AnchorWeight.total f (core 0)
  simp only [whole,card_univ,sum_const,nsmul_eq_mul] at sum
  change (∑x∈core (0:H),mass P color x)=_ at sum
  have cs : (core (0:H)).card+1=Fintype.card H:=by
    simpa [core] using card_erase_add_one (mem_univ (0:H))
  unfold score drift
  rw [sum_sub_distrib,←Nat.cast_sum,sum,sum_const,nsmul_eq_mul,←Nat.cast_mul,←cs,Nat.mul_add,Nat.mul_one]
  push_cast;ring

theorem extend (L : ℕ) (nav : navigates M P i₀ (0:H) L) (T : Finset H) (room : T.card<(core (0:H)).card)
    (positive : 0<score (drift P color) T) (full : 0<score (drift P color) (core (0:H)))
    (cuts : ∀B : Finset H,B.Nonempty → B≠univ → 0<flux (drift P color) B) :
    ∃u : List A,u.length≤L ∧ 0<score (drift P color) (pre M P i₀ 0 color u T) ∧
      T.card<(pre M P i₀ 0 color u T).card:=by
  let f (i : J) (x : H):=color (P (i,x))
  have pos:=(realMass (mass P color) (Fintype.card J) T).mp positive
  obtain ⟨i,more⟩:=AnchorWeight.cell f T pos
  let B:=AnchorWeight.slice f T i
  obtain ⟨p,good,large⟩:=AnchorCut.choose _ full cuts B T.card more room
  obtain ⟨u,ul,action⟩:=nav i p
  have rule (j : H) (hr : j∈core 0) : color (M.evalFrom (P (i₀,j)) u)∈T ↔ p+j∈B:=by
    rw [action j hr,add_comm j p];simp [B,AnchorWeight.slice,f]
  have same : pre M P i₀ 0 color u T=sectionOf B p:=by
    ext j;simp only [pre,sectionOf,mem_filter];exact and_congr_right (rule j)
  exact ⟨u,ul,same ▸ good,same ▸ large⟩

theorem route (L : ℕ) (nav : navigates M P i₀ (0:H) L) (v : List A)
    (decoder : ∀q,M.evalFrom q v=P (i₀,color q)) (inside : ∀q,color q≠0)
    (cuts : ∀B : Finset H,B.Nonempty → B≠univ → 0<flux (drift P color) B) :
    ∃parts : List (List A),parts.length≤(core (0:H)).card-1 ∧
      (∀z∈parts,∃u : List A,z=u++v ∧ u.length≤L) ∧
      M.IsSynchronizingWord (v++parts.flatten) ∧
      (v++parts.flatten).length≤v.length+((core (0:H)).card-1)*(L+v.length):=by
  classical
  let R:=core (0:H)
  let e (x : H):=P (i₀,x)
  let σ:=drift P color
  let Good (T : Finset H):=0<score σ T
  let menu (z : List A):=∃u : List A,z=u++v ∧ u.length≤L
  have mpos : 0<Fintype.card J:=Fintype.card_pos_iff.mpr ⟨i₀⟩
  have full : 0<score σ R:=by rw [show score σ R = (Fintype.card J : ℤ) from total P color inside];exact_mod_cast mpos
  obtain ⟨y,yr,yp⟩ : ∃y∈R,0<σ y:=by
    by_contra! all;exact (not_lt_of_ge (Finset.sum_nonpos all)) full
  have step (T : Finset H) (_sub : T⊆R) (ok : Good T) (room : T.card<R.card) :
      ∃(z : List A) (U : Finset H),menu z ∧ z.length≤L+v.length ∧ U⊆R ∧ Good U ∧ T.card<U.card ∧
        ∀i∈U,∃j∈T,M.evalFrom (e i) z=e j:=by
    obtain ⟨u,ul,keep,grow⟩:=extend M P i₀ color L nav T room ok full cuts
    refine ⟨u++v,pre M P i₀ 0 color u T,⟨u,rfl,ul⟩,by simp;omega,filter_subset _ _,keep,grow,?_⟩
    intro i hi;exact ⟨_,(mem_filter.mp hi).2,(DFA.evalFrom_of_append ..).trans (decoder _)⟩
  have g0 : Good {y}:=by simpa [Good,score] using yp
  obtain ⟨parts,count,all,cost,hit⟩:=AnchorIteration.pieces M e R Good menu _ step {y} (singleton_subset_iff.mpr yr) g0
  rw [card_singleton] at count cost
  refine ⟨parts,count,all,⟨e y,?_⟩,by rw [List.length_append];exact Nat.add_le_add_left cost _⟩
  intro q
  obtain ⟨j,hj,done⟩:=hit (color q) (mem_erase.mpr ⟨inside q,mem_univ _⟩)
  rw [DFA.evalFrom_of_append,decoder]
  simpa only [mem_singleton.mp hj] using done

#print axioms route
end AnchorCutRaw
