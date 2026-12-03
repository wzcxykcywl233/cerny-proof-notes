import AnchorBoundary
import AnchorWeight
import AnchorIteration
/-! Reset word from cell translates and an entrance-fibre imbalance, all
on the physical alphabet. Gives an explicit list of at most r-1 actual
segments sharing the same entrance suffix. -/
namespace AnchorPhysical
open Finset AnchorWeight
open scoped Classical
variable {A Q H J : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype J]
variable (M : DFA A Q) (P : J × H ≃ Q) (i₀ : J) (c : H) (color : Q → H)

def core (c : H) := univ.erase c
def mass (P : J × H ≃ Q) (color : Q → H) := weight (fun i x => color (P (i,x)))
def pre (u : List A) (T : Finset H) := (core c).filter (fun x => color (M.evalFrom (P (i₀,x)) u)∈T)

def navigates (L : ℕ) := ∀i : J,∀s : H,∃u : List A,u.length≤L ∧
      ∀x∈core c,M.evalFrom (P (i₀,x)) u=P (i,x+s)

theorem extend (y : H) (yc : y≠c) (gen : ∀a b : H,∃n : ℕ,a+n • (y-c)=b)
    (L : ℕ) (nav : navigates M P i₀ c L) (T : Finset H) (room : T.card<(core c).card)
    (surplus : Fintype.card J*T.card<∑x∈T,mass P color x) :
    ∃u : List A,u.length≤L ∧ y∈pre M P i₀ c color u T ∧ T.card<(pre M P i₀ c color u T).card:=by
  classical
  let f i x:=color (P (i,x))
  obtain ⟨i,more⟩:=AnchorWeight.cell f T surplus
  let B:=slice f T i
  obtain ⟨s,hit,gain⟩:=AnchorBoundary.choose c y yc gen B T.card more room
  obtain ⟨u,ul,action⟩:=nav i s
  have rule (x : H) (xh : x∈core c) : color (M.evalFrom (P (i₀,x)) u)∈T ↔ x+s∈B:=by
    rw [action x xh];simp [B,AnchorWeight.slice,f]
  have same : pre M P i₀ c color u T=(core c).filter (fun x => x+s∈B):=by
    ext x;simp only [pre,mem_filter];exact and_congr_right (rule x)
  have coreY : y∈core c:=mem_erase.mpr ⟨yc,mem_univ _⟩
  exact ⟨u,ul,mem_filter.mpr ⟨coreY,(rule _ coreY).mpr hit⟩,same ▸ gain⟩

theorem route (y : H) (yc : y≠c) (gen : ∀a b : H,∃n : ℕ,a+n • (y-c)=b)
    (L : ℕ) (nav : navigates M P i₀ c L) (v : List A)
    (decoder : ∀q,M.evalFrom q v=P (i₀,color q)) (inside : ∀q,color q≠c)
    (weighted : Fintype.card J+∑x∈(core c).erase y,(Fintype.card J-mass P color x) < mass P color y) :
    ∃parts : List (List A),parts.length≤(core c).card-1 ∧
      (∀z∈parts,∃u : List A,z=u++v ∧ u.length≤L) ∧
      M.IsSynchronizingWord (v++parts.flatten) ∧
      (v++parts.flatten).length≤v.length+((core c).card-1)*(L+v.length):=by
  classical
  let R:=core c
  let e (x : H):=P (i₀,x)
  let Good (T : Finset H):=y∈T
  let menu (z : List A):=∃u : List A,z=u++v ∧ u.length≤L
  have step (T : Finset H) (sub : T⊆R) (yt : Good T) (room : T.card<R.card) :
      ∃(z : List A) (U : Finset H),menu z ∧ z.length≤L+v.length ∧ U⊆R ∧ Good U ∧ T.card<U.card ∧
        ∀i∈U,∃j∈T,M.evalFrom (e i) z=e j:=by
    have pos:=AnchorWeight.target R T y _ (mass P color) sub yt weighted
    obtain ⟨u,ul,keep,grow⟩:=extend M P i₀ c color y yc gen L nav T room pos
    refine ⟨u++v,pre M P i₀ c color u T,⟨u,rfl,ul⟩,by simp;omega,filter_subset _ _,keep,grow,?_⟩
    intro i hi
    exact ⟨_,(mem_filter.mp hi).2,(DFA.evalFrom_of_append ..).trans (decoder _)⟩
  have init : {y}⊆R:=singleton_subset_iff.mpr (mem_erase.mpr ⟨yc,mem_univ _⟩)
  obtain ⟨parts,count,all,cost,hit⟩:=AnchorIteration.pieces M e R Good menu _ step {y} init (mem_singleton_self y)
  rw [card_singleton] at count cost
  refine ⟨parts,count,all,⟨e y,?_⟩,by rw [List.length_append];exact Nat.add_le_add_left cost _⟩
  intro q
  obtain ⟨j,hj,done⟩:=hit (color q) (mem_erase.mpr ⟨inside q,mem_univ _⟩)
  simpa only [DFA.evalFrom_of_append,decoder,mem_singleton.mp hj] using done

#print axioms extend
#print axioms route
end AnchorPhysical
