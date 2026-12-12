import FinalAll
/-! Additional physical distance layers constrain a window of permutations. -/
namespace LongReturns
/- Mixed bound for early physical arrivals and late return collisions.
A split of a distance layer costs one extra dimension, independently of
all other layers and of the three-block projection. -/
namespace LateFrontier
open Finset Module SaturatedRows LateWindow
variable {A Q I : Type*}
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (g : I → Fin 3)

def Hit (w : List A) (q : Q) := ∃ i : I,row M e w i=q
def Fresh (j : ℕ) (q : Q) :=
  (∃ w : List A,w.length≤j+1 ∧ Hit M e w q) ∧
  ∀ w : List A,w.length≤j → ¬ Hit M e w q
def Uniform (j : ℕ) : Prop :=
  ∀ x y : Q,Fresh M e j x → Fresh M e j y →
    ∀ w : List A,w.length≤j+1 → Hit M e w x → Hit M e w y
noncomputable def losses (m : ℕ) : ℕ := by
  classical
  exact ((range m).filter (fun j => ¬ Uniform M e j)).card

theorem read [Fintype I] (w : List A) (q : Q) (inj : Function.Injective (row M e w))
    (hit : Hit M e w q) : tally (row M e w) q=1 := by
  classical
  obtain ⟨i,rfl⟩:=hit
  unfold tally
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
  · simp [atom]
  · intro j _ ji
    have ne : row M e w i≠row M e w j:=fun eq => ji (inj eq.symm)
    simp [atom,ne]
  · simp

theorem splitCost [Fintype Q] [Fintype I] (j : ℕ)
    (perms : ∀ w : List A,w.length≤j+1 → Function.Injective (ret M e c w))
    (bad : ¬ Uniform M e j) :
    finrank ℚ (level M e j)+2 ≤ finrank ℚ (level M e (j+1)) := by
  classical
  unfold Uniform at bad
  push Not at bad
  obtain ⟨x,y,fx,fy,w,wl,xw,yw⟩:=bad
  obtain ⟨u,ul,yu⟩:=fy.1
  have none (v : List A) (q : Q) (miss : ¬ Hit M e v q) : tally (row M e v) q=0:=
    read_empty _ _ (fun i eq => miss ⟨i,eq⟩)
  have initial (q : Q) (fq : Fresh M e j q) : tally e q=0:=none [] q (fq.2 _ (by simp))
  have before (q : Q) (fq : Fresh M e j q) : level M e j≤(Finsupp.lapply (R:=ℚ) (M:=ℚ) q).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,vl,rfl⟩
    change diff M e v q=0
    rw [diff,Finsupp.sub_apply,initial q fq,none v q (fq.2 v vl),sub_self]
  have after (v : List A) (vl : v.length≤j+1) (q : Q) (fq : Fresh M e j q) (vq : Hit M e v q) :
      diff M e v q=1:=by
    have inj : Function.Injective (row M e v):=fun _ _ eq => perms v vl (congrArg c eq)
    rw [diff,Finsupp.sub_apply,initial q fq,read M e v q inj vq,sub_zero]
  let K:=level M e (j+1) ⊓ (Finsupp.lapply (R:=ℚ) (M:=ℚ) y).ker
  have below : level M e j < K:=by
    apply lt_of_le_not_ge (le_inf (SaturatedRows.mono M e (Nat.le_succ _)) (before y fy))
    intro incl
    have hw : diff M e w∈K:=by
      refine ⟨gen M e w wl,?_⟩
      change diff M e w y=0
      rw [diff,Finsupp.sub_apply,initial y fy,none w y yw,sub_self]
    have zero : diff M e w x=0:=before x fx (incl hw)
    exact one_ne_zero ((after w wl x fx xw).symm.trans zero)
  have above : K < level M e (j+1):=by
    apply lt_of_le_not_ge inf_le_left
    intro incl
    have zero : diff M e u y=0:=(incl (gen M e u ul)).2
    exact one_ne_zero ((after u ul y fy yu).symm.trans zero)
  have b:=Submodule.finrank_lt_finrank_of_lt below
  have a:=Submodule.finrank_lt_finrank_of_lt above
  omega

theorem growth [Fintype Q] [Fintype I] (D : ℕ)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w)) :
    level M e D≤(push c).ker ∧ ∀ i : ℕ,i≤D → i+losses M e i≤finrank ℚ (level M e i) := by
  classical
  obtain ⟨top,inc⟩:=SaturatedLayers.strict M e c D perms late
  have dims (i : ℕ) (id : i≤D) : i+losses M e i≤finrank ℚ (level M e i) := by
    induction i with
    | zero => simp [losses]
    | succ i ih =>
      have prior:=ih (by omega)
      by_cases good : Uniform M e i
      · have advance:=Submodule.finrank_lt_finrank_of_lt (inc i (by omega))
        have eq : losses M e (i+1)=losses M e i:=by simp [losses,range_add_one,filter_insert,good]
        omega
      · have advance:=splitCost M e c i (fun w wl => perms w (wl.trans id)) good
        have eq : losses M e (i+1)=losses M e i+1:=by simp [losses,range_add_one,filter_insert,good]
        omega
  exact ⟨top,dims⟩

theorem plain [Fintype Q] [Fintype I] (ontoC : Function.Surjective c) (D : ℕ)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w)) :
    D+losses M e D≤Fintype.card Q-Fintype.card I := by
  obtain ⟨top,dims⟩:=growth M e c D perms late
  rw [←ker_size c ontoC]
  exact (dims D le_rfl).trans (Submodule.finrank_mono top)

theorem bound [Fintype Q] [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (ontoC : Function.Surjective c) (onto : Function.Surjective g)
    (l D : ℕ) (ld : l≤D)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w))
    (stable : ∀w : List A,w.length≤l → ∀i,g (ret M e c w i)=g i) :
    D+l+losses M e (D-l)≤Fintype.card Q-Fintype.card I := by
  classical
  have base : Function.Injective (c ∘ e):=perms [] (by simp)
  have drop (k : ℕ) (kl : k≤l) : finrank ℚ (blind M c g k)+2*k ≤ Fintype.card Q-Fintype.card I := by
    induction k with
    | zero =>
      have sub : blind M c g 0 ≤ (push c).ker := fun _ h => h.1
      simpa [ker_size c ontoC] using Submodule.finrank_mono sub
    | succ k ih =>
      have step:=two M e c g reach base onto k (fun w wl => stable w (by omega))
      have old:=ih (by omega)
      omega
  have top:=drop l le_rfl
  obtain ⟨_,dims⟩:=growth M e c D perms late
  have lower : level M e (D-l) ≤ blind M c g l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,wl,rfl⟩
    refine ⟨(invisible M e c w base).mpr (perms w (by omega)),?_⟩
    intro u ul
    have proj : scan M c g u (diff M e w)=
        push g (tally (ret M e c (w++u))-tally (ret M e c u)) := by
      unfold scan
      rw [projected,map_sub,push_tally,push_tally]
      simp [ret,row,Function.comp_def,DFA.evalFrom_of_append]
      rfl
    rw [proj,bij (perms _ (by simp;omega)),bij (perms _ (by omega)),sub_self,map_zero]
  have a1:=Submodule.finrank_mono lower
  have a2:=dims (D-l) (by omega)
  omega

theorem rigid [Fintype Q] [Fintype I] (reach : ∀p q : Q,∃w : List A,M.evalFrom p w=q)
    (ontoC : Function.Surjective c) (onto : Function.Surjective g)
    (l D : ℕ) (ld : l≤D)
    (perms : ∀w : List A,w.length≤D → Function.Injective (ret M e c w))
    (late : ∃w : List A,¬Function.Injective (ret M e c w))
    (stable : ∀w : List A,w.length≤l → ∀i,g (ret M e c w i)=g i)
    (sat : Fintype.card Q-Fintype.card I≤D+l) :
    ∀ j,j<D-l → Uniform M e j := by
  classical
  have b:=bound M e c g reach ontoC onto l D ld perms late stable
  intro j jl
  by_contra bad
  have pos : 0<losses M e (D-l):=card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr jl,bad⟩⟩
  omega

end LateFrontier


#print axioms LateFrontier.bound
#print axioms LateFrontier.plain
#print axioms LateFrontier.rigid
end LongReturns
