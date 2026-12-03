import PhysicalOrbitLayers

/-! A shortest raw exit carries an entire coherent packet through the same
global distance shell. The charges attached to different components and
different depths use disjoint physical states. -/
namespace ThickOrbitLayers
open Finset SaturatedRows PhysicalOrbitLayers
variable {I Q A O : Type*} [Fintype I] [Fintype Q] [DecidableEq Q] [DecidableEq O]
variable (M : DFA A Q) (e : I → Q) (c : Q → I) (f : I → O)

theorem packet (j : ℕ) (o : O) (u : List A) (early : j<u.length)
    (least : ∀ v : List A,v.length<u.length → ∀ k,f k=o → f (ret M e c v k)=o)
    (short : ∀ v : List A,v.length≤j+1 → ∀ k,f (ret M e c v k)=f k)
    (D : Finset I) (starts : ∀ i∈D,f i=o) (exits : ∀ i∈D,f (ret M e c u i)≠o)
    (inj : Function.Injective (ret M e c u)) :
    D.card ≤ ((shell M e j).filter fun z => f (c z)=o).card := by
  classical
  let pre:=u.take (j+1)
  let rem:=u.drop (j+1)
  have full : pre++rem=u := List.take_append_drop _ _
  have lenp : pre.length=j+1 := by simp [pre,List.length_take];omega
  have lenr : rem.length=u.length-(j+1) := by simp [rem]
  let atP (i : I):=M.evalFrom (e i) pre
  have finish (i : I) : c (M.evalFrom (atP i) rem)=ret M e c u i := by
    change c (M.evalFrom (M.evalFrom _ _) _)=_
    rw [←DFA.evalFrom_of_append,full];rfl
  have ip : Function.Injective atP := by
    intro i k eq
    apply inj
    rw [←finish,←finish,eq]
  have covered : D.image atP ⊆ (shell M e j).filter fun z => f (c z)=o := by
    intro z hz
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
    have same : f (c (atP i))=o := (short pre lenp.le i).trans (starts i hi)
    apply mem_filter.mpr
    refine ⟨mem_sdiff.mpr ⟨(near_iff M e _ _).mpr ⟨i,pre,lenp.le,rfl⟩,?_⟩,same⟩
    intro shallow
    obtain ⟨k,w,wl,ends⟩:=(near_iff M e _ _).mp shallow
    have name : f k=o := by
      have hw:=short w (by omega) k
      change f (c (M.evalFrom (e k) w))=f k at hw
      rw [ends,same] at hw;exact hw.symm
    have before : (w++rem).length<u.length := by simp;omega
    have bad:=least (w++rem) before k name
    change f (c (M.evalFrom (e k) (w++rem)))=o at bad
    rw [DFA.evalFrom_of_append,ends,finish] at bad
    exact exits i hi bad
  simpa only [card_image_of_injective _ ip] using card_le_card covered

theorem layer [Fintype O] (j B h : ℕ)
    (short : ∀ v : List A,v.length≤j+1 → ∀ i,f (ret M e c v i)=f i)
    (perms : ∀ v : List A,v.length≤B → Function.Injective (ret M e c v))
    (coherent : ∀ i,∃ D : Finset I,h≤D.card ∧ ∀ k∈D,f k=f i ∧
        ∀ v : List A,v.length≤B → f (ret M e c v k)=f (ret M e c v i))
    (leave : ∀ o,∃ (i : I) (w : List A),w.length≤B ∧ f i=o ∧ f (ret M e c w i)≠o) :
    h*Fintype.card O ≤ (shell M e j).card := by
  classical
  have bound (o : O) : h≤((shell M e j).filter fun z => f (c z)=o).card := by
    let bad (l : ℕ) := ∃ (u : List A) (i : I),u.length=l ∧ f i=o ∧ f (ret M e c u i)≠o
    obtain ⟨x,v,vl,xo,escaped⟩:=leave o
    have ex : ∃ l,bad l:=⟨_,v,x,rfl,xo,escaped⟩
    obtain ⟨u,i,ulen,start,exit⟩:=Nat.find_spec ex
    have ub : u.length≤B:=ulen.le.trans ((Nat.find_min' ex ⟨v,x,rfl,xo,escaped⟩).trans vl)
    have early : j<u.length := by
      by_contra! small;exact exit ((short u (by omega) i).trans start)
    have least (w : List A) (wl : w.length<u.length) (k : I) (ko : f k=o) :
        f (ret M e c w k)=o := by
      by_contra miss
      have le:=Nat.find_min' ex (show bad w.length from ⟨w,k,rfl,ko,miss⟩)
      omega
    obtain ⟨D,du,same⟩:=coherent i
    exact du.trans (packet M e c f j o u early least short D
      (fun k hk => ((same k hk).1).trans start)
      (fun k hk eq => exit (((same k hk).2 u ub).symm.trans eq)) (perms u ub))
  have compare := Finset.sum_le_sum (s:=univ) (fun (o : O) _ => bound o)
  have total : (shell M e j).card= ∑ o : O,((shell M e j).filter fun z => (f ∘ c) z=o).card :=
    card_eq_sum_card_fiberwise (by simp)
  rw [total]
  simpa [Nat.mul_comm,Function.comp_def] using compare

theorem sumBudget (counts : ℕ → ℕ) (h : ℕ)
    (per : ∀ j,1<counts j → h*counts j≤(shell M e j).card)
    (inj : Function.Injective e) (L : ℕ) :
    Fintype.card I + h*(∑ j ∈ range L,(counts j-1)) ≤ Fintype.card Q := by
  classical
  have base : near M e 0=core e := by
    ext q;rw [near_iff]
    constructor
    · rintro ⟨i,u,le,rfl⟩
      have h : u=[] := List.length_eq_zero_iff.mp (by omega)
      subst u;exact mem_image_of_mem e (mem_univ _)
    · intro mem;obtain ⟨i,_,rfl⟩:=mem_image.mp mem;exact ⟨i,[],by simp,rfl⟩
  have step (k : ℕ) : Fintype.card I + h*(∑ j ∈ range k,(counts j-1)) ≤ (near M e k).card := by
    induction k with
    | zero => simp [base,core,card_image_of_injective _ inj]
    | succ k ih =>
      have sub : near M e k ⊆ near M e (k+1):=DepthPools.mono _ _ (Nat.le_succ _)
      have ns:=card_le_card sub
      have dif : (shell M e k).card=(near M e (k+1)).card-(near M e k).card:=card_sdiff_of_subset sub
      have cost : h*(counts k-1)≤(shell M e k).card := by
        by_cases yes : 1<counts k
        · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (per k yes)
        · have z : counts k-1=0 := by omega
          simp [z]
      rw [sum_range_succ,Nat.mul_add];omega
  exact (step L).trans (card_le_univ _)

#print axioms packet
#print axioms layer
#print axioms sumBudget
end ThickOrbitLayers
