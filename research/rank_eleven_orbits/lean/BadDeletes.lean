import TightOdd

/-! At most two deletions can leave non-bipartite graphs on a set
with all subgraphs on two fewer vertices bipartite. Three such deletions
would give nonadjacent twins in a vertex-critical graph. -/
namespace LongReturns.TightOdd
open Finset
variable {I : Type} [DecidableEq I]

def Bicolour (R : I→I→Prop) (U : Finset I) :=
  ∃ col : I→Fin 2,∀ i∈U,∀ j∈U,R i j → col i≠col j

open scoped Classical in
noncomputable def hood (R : I→I→Prop) (U : Finset I) (i : I) := U.filter (R i)

theorem degreeTwo (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (r : ℕ) (lo : 5≤r) (uc : U.card=r)
    (small : ∀ V : Finset I,V⊆U → V.card<r → Bicolour R V)
    (fail : ¬Bicolour R U) (x : I) (hx : x∈U) :
    (hood R U x).card=2 := by
  classical
  let g : Fin r ≃ U := (Fintype.equivFinOfCardEq (α:=U) (by simpa using uc)).symm
  let S (i j : Fin r) := R (g i).val (g j).val
  have ss (i j) (h : S i j) : S j i:=sym _ _ h
  have tiny (X : Finset (Fin r)) (n : X.card<r) : Bicolour S X := by
    let Y:=X.image (fun i => (g i).val)
    have sub : Y⊆U:=image_subset_iff.mpr (fun i _ => (g i).property)
    obtain ⟨col,ok⟩:=small Y sub (lt_of_le_of_lt card_image_le n)
    exact ⟨fun i => col (g i).val,fun i hi j hj => ok _ (mem_image_of_mem _ hi) _ (mem_image_of_mem _ hj)⟩
  have full : ¬∃ col : Fin r→Fin 2,∀ i j,S i j → col i≠col j := by
    rintro ⟨col,ok⟩
    apply fail
    refine ⟨fun y => if h : y∈U then col (g.symm ⟨y,h⟩) else 0,?_⟩
    intro i hi j hj edge
    simp only [dif_pos hi,dif_pos hj]
    apply ok
    simpa [S] using edge
  obtain ⟨f,step,back⟩:=rigid S S ss ss (fun _ _ => id) tiny full
  let a:=f.trans g
  obtain ⟨i,h⟩:=a.surjective ⟨x,hx⟩
  have xi : (a i).val=x := congrArg Subtype.val h
  have edges (j : Fin r) : R x (a j).val ↔ Adj i j := by
    rw [←xi]
    exact ⟨back i j,step i j⟩
  let p : Fin r:=⟨if i.val=0 then r-1 else i.val-1,by split <;> omega⟩
  let q : Fin r:=⟨if i.val+1=r then 0 else i.val+1,by split <;> omega⟩
  have neq : (a p).val≠(a q).val := by
    intro eq
    have he : p.val=q.val:=congrArg Fin.val (a.injective (Subtype.ext eq))
    simp only [p,q] at he
    split_ifs at he <;> omega
  have which (j : Fin r) : Adj i j ↔ j=p ∨ j=q := by
    simp only [Adj,Fin.ext_iff,p,q]
    split_ifs <;> omega
  have pair : hood R U x={(a p).val,(a q).val} := by
    ext z
    by_cases hz : z∈U
    · obtain ⟨j,hj⟩:=a.surjective ⟨z,hz⟩
      have zj : (a j).val=z := congrArg Subtype.val hj
      have test (b : Fin r) : z=(a b).val ↔ j=b :=
        ⟨fun eq => a.injective (Subtype.ext (zj.trans eq)),fun eq => by rw [←eq,zj]⟩
      have check : R x z ↔ j=p ∨ j=q:=by rw [←zj,edges,which]
      simp only [hood,mem_filter,hz,true_and,mem_insert,mem_singleton,test,check]
    · have out (j : Fin r) : z≠(a j).val := fun eq => hz (eq ▸ (a j).property)
      simp [hood,hz,out]
  rw [pair,card_pair neq]

theorem sameNeighbour (R : I→I→Prop) (U : Finset I)
    (x y i : I) (hx : x∈U) (hy : y∈U)
    (a : (hood R (U.erase x) i).card=2) (b : (hood R (U.erase y) i).card=2) :
    R i x ↔ R i y := by
  classical
  have erase (t : I) : hood R (U.erase t) i=(hood R U i).erase t := by
    ext v
    simp only [hood,mem_filter,mem_erase]
    tauto
  have count (t : I) (ht : t∈U) (eq : (hood R (U.erase t) i).card=2) :
      R i t ↔ (hood R U i).card=3 := by
    rw [erase] at eq
    by_cases yes : R i t
    · rw [card_erase_of_mem (show t∈hood R U i by simp [hood,ht,yes])] at eq
      exact iff_of_true yes (by omega)
    · rw [erase_eq_of_notMem (show t∉hood R U i by simp [hood,yes])] at eq
      exact iff_of_false yes (by omega)
  exact (count x hx a).trans (count y hy b).symm

theorem notThree (R : I→I→Prop) (sym : ∀ i j,R i j → R j i)
    (U : Finset I) (r : ℕ) (lo : 5≤r) (uc : U.card=r+1)
    (small : ∀ V : Finset I,V⊆U → V.card<r → Bicolour R V)
    (x y z : I) (hx : x∈U) (hy : y∈U) (hz : z∈U) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (nx : ¬Bicolour R (U.erase x)) (ny : ¬Bicolour R (U.erase y)) (nz : ¬Bicolour R (U.erase z)) :
    False := by
  classical
  have deg (t : I) (ht : t∈U) (no : ¬Bicolour R (U.erase t)) (i : I) (hi : i∈U) (ne : i≠t) :=
    degreeTwo R sym (U.erase t) r lo (by rw [card_erase_of_mem ht,uc];omega)
      (fun V sub => small V (sub.trans (erase_subset _ _))) no i (mem_erase.mpr ⟨ne,hi⟩)
  have twins (i : I) (hi : i∈U) (ix : i≠x) (iy : i≠y) : R i x ↔ R i y :=
    sameNeighbour R U x y i hx hy (deg x hx nx i hi ix) (deg y hy ny i hi iy)
  have colour (W : Finset I) (s : W⊆U) (wc : W.card≤3) : Bicolour R W := small W s (by omega)
  have ir (i : I) (hi : i∈U) : ¬R i i := by
    obtain ⟨c,ok⟩:=colour {i} (by simpa using hi) (by simp)
    exact fun h => ok i (by simp) i (by simp) h rfl
  have non : ¬R x y := by
    intro edge
    have xz' := (sameNeighbour R U y z x hy hz (deg y hy ny x hx xy) (deg z hz nz x hx xz)).mp edge
    have zy := (twins z hz xz.symm yz.symm).mp (sym _ _ xz')
    obtain ⟨c,ok⟩:=colour {x,y,z} (by simp [insert_subset_iff,hx,hy,hz])
      (by rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz])
    have a:=ok x (by simp) y (by simp) edge
    have b:=ok x (by simp) z (by simp) xz'
    have d:=ok z (by simp) y (by simp) zy
    omega
  let V:=(U.erase z).erase x
  have sz : V.card<r := by
    rw [show V=(U.erase z).erase x from rfl,card_erase_of_mem (mem_erase.mpr ⟨xz,hx⟩),card_erase_of_mem hz]
    omega
  obtain ⟨c,ok⟩:=small V ((erase_subset _ _).trans (erase_subset _ _)) sz
  apply nz
  let f (i : I) := if i=x then y else i
  have lands (i) (hi : i∈U.erase z) : f i∈V := by
    unfold f
    split
    · exact mem_erase.mpr ⟨xy.symm,mem_erase.mpr ⟨yz,hy⟩⟩
    · exact mem_erase.mpr ⟨by assumption,hi⟩
  refine ⟨c ∘ f,fun i hi j hj h => ok _ (lands i hi) _ (lands j hj) ?_⟩
  unfold f
  split_ifs with a b
  · subst i;subst j;exact (ir _ hx h).elim
  · subst i
    exact sym _ _ ((twins j (mem_erase.mp hj).2 b (fun t => non (t ▸ h))).mp (sym _ _ h))
  · subst j
    exact (twins i (mem_erase.mp hi).2 a (fun t => non (sym _ _ (t ▸ h)))).mp h
  · exact h

#print axioms degreeTwo
#print axioms notThree
end LongReturns.TightOdd
