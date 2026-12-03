import SaturatedPhysical

/-! A genuine fibre difference has a common sign across the entire raw
alphabet. Its two nonzero signs give the source and target of the oriented
gates as seen by every individual physical state. -/
namespace SaturatedSigns
open Finset Module SaturatedRows SaturatedLayers SaturatedPencil SaturatedEdge SaturatedPhysical
variable {I Q A : Type*} [Fintype I] [DecidableEq I] [Fintype Q]

theorem delta (f : I → I) (m d : I) (edge : Direction f m d) : tally f-tally id=atom d-atom m := by
  obtain ⟨ne,miss,dup,rest⟩:=edge
  have ident (y : I) : SaturatedEdge.multiplicity (id : I → I) y=1 := by
    have cnt:=tally_count (id : I → I) y
    rw [read_one] at cnt
    exact_mod_cast cnt.symm
  ext y
  by_cases ym : y=m
  · subst y;simp only [Finsupp.sub_apply,tally_count,ident,miss];simp [atom,ne,ne.symm]
  by_cases yd : y=d
  · subst y;simp only [Finsupp.sub_apply,tally_count,ident,dup];norm_num [atom,ne,ne.symm]
  · simp only [Finsupp.sub_apply,tally_count,ident,rest _ ym yd]
    simp [atom,ym,yd,Ne.symm ym,Ne.symm yd]

theorem signed (i j m d : I) (ne : m≠d) (s : ℚ) (eq : atom i-atom j=s • (atom d-atom m)) :
    (s=0 ∧ i=j) ∨ (s=1 ∧ i=d ∧ j=m) ∨ (s=(-1) ∧ i=m ∧ j=d) := by
  classical
  by_cases same : i=j
  · subst j
    have p:=congrArg (fun v : Row I => v d) eq
    simp [atom,ne,ne.symm] at p
    exact Or.inl ⟨by simpa using p.symm,rfl⟩
  obtain ⟨x,y⟩:=support_pair i j d m same s eq
  rcases x with xi|xi <;> rcases y with yj|yj
  · exact (same (xi.trans yj.symm)).elim
  · right;left;refine ⟨?_,xi,yj⟩
    have read:=congrArg (fun v : Row I => v d) eq
    simp [xi,yj,atom,ne,ne.symm] at read;linarith
  · right;right;refine ⟨?_,xi,yj⟩
    have read:=congrArg (fun v : Row I => v d) eq
    simp [xi,yj,atom,ne,ne.symm] at read;linarith
  · exact (same (xi.trans yj.symm)).elim

theorem residual (K H : Submodule ℚ (Row Q)) (hk : H≤K) (gap : finrank ℚ H+1=finrank ℚ K)
    (u : Row Q) (inside : u∈K) (out : u∉H) (x : Row Q) (xin : x∈K) : ∃ s : ℚ,x-s • u∈H := by
  let W:=H ⊔ Submodule.span ℚ {u}
  have uw : u∈W := (show Submodule.span ℚ {u}≤W from le_sup_right) (Submodule.subset_span (by simp))
  have sub : W≤K := sup_le hk (Submodule.span_le.mpr (by simpa using inside))
  have strict : H<W := lt_of_le_not_ge le_sup_left (fun h => out (h uw))
  have large:=Submodule.finrank_lt_finrank_of_lt strict
  have eq : W=K := Submodule.eq_of_le_of_finrank_le sub (by omega)
  obtain ⟨y,hy,z,hz,sum⟩:=Submodule.mem_sup.mp (show x∈W from eq ▸ xin)
  obtain ⟨a,za⟩:=Submodule.mem_span_singleton.mp hz
  exact ⟨a,by rw [←sum,za,add_sub_cancel_right];exact hy⟩

theorem normalized (M : DFA A Q) (e : I → Q) (c : Q → I) (onto : Function.Surjective c) (d : ℕ) (dp : 0<d)
    (dim : d=Fintype.card Q-Fintype.card I) (short : ∀ w : List A,w.length≤d → Function.Injective (ret M e c w))
    (late : ∃ w : List A,¬Function.Injective (ret M e c w))
    (u : List A) (ul : u.length=d) (first : diff M e u∉level M e (d-1)) (q z : Q) (same : c q=c z) :
    ∃ s : ℚ,∀ a : A,push (fun x => c (M.step x a)) (atom q-atom z)=s • (test M c a (diff M e u)) := by
  obtain ⟨eq,counts⟩:=full M e c onto d dim short late
  have sub : level M e (d-1)≤(push c).ker := (mono M e (Nat.sub_le _ _)).trans eq.le
  have gap : finrank ℚ (level M e (d-1))+1=finrank ℚ (push c).ker := by
    rw [counts _ (Nat.sub_le _ _),ker_size c onto,←dim];omega
  obtain ⟨s,h⟩:=residual _ _ sub gap (diff M e u) (eq.le (gen M e u ul.le)) first _ (pair_mem c same)
  refine ⟨s,?_⟩;intro a
  have zero := previous M e c d dp short a h
  change (test M c a) ((atom q-atom z)-s • diff M e u)=0 at zero
  rwa [map_sub,map_smul,sub_eq_zero] at zero

theorem output (M : DFA A Q) (e : I → Q) (c : Q → I) (u : List A) (a : A)
    (base : Function.Injective (ret M e c [a])) (m d : I) (gate : Direction (ret M e c (u++[a])) m d) :
    test M c a (diff M e u)=atom d-atom m := by
  change push (fun x => c (M.step x a)) (diff M e u)=_
  rw [projected]
  have after : ret M e (fun x => c (M.step x a)) u=ret M e c (u++[a]) := by funext i;simp [ret,row,DFA.evalFrom_of_append]
  rw [after,show (fun x => c (M.step x a)) ∘ e=ret M e c [a] from rfl,bij base]
  exact delta _ m d gate

#print axioms signed
#print axioms normalized
end SaturatedSigns
