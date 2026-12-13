import EightEdges

/-! The 5+2+2+2 partition. Eight edges across the 5-by-2 cut give
three full stars. Any two such sets of centres intersect. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open scoped Classical
variable {α Q : Type}

private theorem stars {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X A : Finset I) (cx : Cell M e c l X) (ca : Cell M e c l A)
    (sx : X.card=5) (sa : A.card=2) (cost : R+7*(l+1)≤T)
    (h : ∃ i∈X,∃ j∈A,Blocked M e T i j) :
    ∃ H : Finset I,H⊆X ∧ 3≤H.card ∧ ∀ x∈H,∀ i∈A,Blocked M e R i x := by
  obtain ⟨x,hx,y,hy,edge⟩:=h
  have b:=eightEdges entry perm cx ca (by rw [sx,sa];decide) (by rw [sx,sa];decide)
    cost hx hy edge
  rw [sumRows] at b
  let H:=X.filter fun u => ∀ i∈A,Blocked M e R i u
  have bound (u : I) (hu : u∈X) :
      (A.filter (Blocked M e R u)).card ≤ (if u∈H then 1 else 0) + 1 := by
    have sub:=filter_subset (Blocked M e R u) A
    have lim:=card_le_card sub
    split
    · omega
    · rename_i miss
      by_contra! two
      have eq:=eq_of_subset_of_card_le sub (by omega)
      apply miss
      refine mem_filter.mpr ⟨hu,?_⟩
      intro i hi
      have z : i∈A.filter (Blocked M e R u) := by rw [eq];exact hi
      exact (mem_filter.mp z).2.rev
  have add:=sum_le_sum bound
  have he : X.filter (fun u => u∈H) = H := by ext i;simp [H]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at add
  exact ⟨H,filter_subset _ _,by omega,fun _ hu => (mem_filter.mp hu).2⟩

private theorem finish52 {M : DFA α Q} {e : I→Q} {R : ℕ}
    (X A C D : Finset I) (cover : ∀ i,i∈X ∨ i∈A ∨ i∈C ∨ i∈D)
    (xa : ∀ i∈X,∃ j∈A,Blocked M e R i j)
    (t : I) (at' : ∀ i∈A,Blocked M e R i t)
    (ct : ∀ i∈C,Blocked M e R i t ∨ ∃ j,Blocked M e R i j ∧ Blocked M e R j t)
    (leaves : ∀ i∈D,∃ j∉D,Blocked M e R i j) :
    ∃ x,∀ i,WithinThree M e R x i := by
  have near (i : I) (hi : i∉D) : Blocked M e R i t ∨ ∃ j,Blocked M e R i j ∧ Blocked M e R j t := by
    rcases cover i with a|a|a|a
    · obtain ⟨j,hj,b⟩:=xa i a
      exact Or.inr ⟨j,b,at' j hj⟩
    · exact Or.inl (at' i a)
    · exact ct i a
    · exact (hi a).elim
  refine ⟨t,?_⟩
  intro i
  by_cases hd : i∈D
  · obtain ⟨j,hj,ij⟩:=leaves i hd
    rcases near j hj with jx|⟨z,jz,zx⟩
    · exact Or.inl ⟨j,ij,jx⟩
    · exact Or.inr ⟨j,z,ij,jz,zx⟩
  rcases near i hd with ix|ix
  · exact Or.inr ⟨t,i,ix,ix.rev,ix⟩
  exact Or.inl ix

theorem pivot52 {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (X A C D : Finset I) (cx : Cell M e c l X) (ca : Cell M e c l A)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (sx : X.card=5) (sa : A.card=2) (sc : C.card=2) (sd : D.card=2)
    (cover : ∀ i,i∈X ∨ i∈A ∨ i∈C ∨ i∈D)
    (xc : Disjoint X C) (ac : Disjoint A C)
    (cost : R+7*(l+1)≤T)
    (cross : ∀ U : Finset I,U.Nonempty → U≠univ → ∃ i∈U,∃ j∉U,Blocked M e T i j)
    (h : ∃ i∈X,∃ j∈A,Blocked M e T i j) :
    ∃ x,∀ i,WithinThree M e R x i := by
  obtain ⟨H,sub,big,star⟩:=stars entry perm X A cx ca sx sa cost h
  obtain ⟨x,hx,y,hy,edge⟩:=h
  have xa:=spread entry cx ca (show R+(X.card-1)*(l+1)≤T by rw [sx];omega) hx hy edge
  have proper : X∪A≠univ := by
    obtain ⟨i,hi⟩:=cc.1
    intro eq
    rcases mem_union.mp (show i∈X∪A by rw [eq];exact mem_univ _) with u|u
    · exact disjoint_left.mp xc u hi
    · exact disjoint_left.mp ac u hi
  obtain ⟨u,hu,v,hv,uv⟩:=cross (X∪A) ⟨x,mem_union_left _ hx⟩ proper
  have next (V W : Finset I) (cv : Cell M e c l V) (cw : Cell M e c l W)
      (sv : V.card=2) (sw : W.card=2)
      (all : ∀ i,i∈X ∨ i∈A ∨ i∈V ∨ i∈W) (vv : v∈V) :
      ∃ t,∀ i,WithinThree M e R t i := by
    obtain ⟨b,hb,d,hd,bd⟩:=cross W cw.1 cw.2.1
    have leaves:=outsideSpread entry cw (show R+(W.card-1)*(l+1)≤T by rw [sw];omega) hb hd bd
    rcases mem_union.mp hu with ux|ua
    · obtain ⟨J,ss,jb,jstar⟩:=stars entry perm X V cx cv sx sv cost ⟨u,ux,v,vv,uv⟩
      have hit : (H∩J).Nonempty := by
        have top:=card_le_card (union_subset sub ss)
        have eq:=card_union_add_card_inter H J
        exact card_pos.mp (by omega)
      obtain ⟨t,ht⟩:=hit
      exact finish52 X A V W all xa t (star t (mem_inter.mp ht).1)
        (fun i hi => Or.inl (jstar t (mem_inter.mp ht).2 i hi)) leaves
    obtain ⟨t,ht⟩:=card_pos.mp (show 0<H.card by omega)
    have va:=spread entry cv ca (show R+(V.card-1)*(l+1)≤T by rw [sv];omega) vv ua uv.rev
    apply finish52 X A V W all xa t (star t ht) _ leaves
    intro i hi
    obtain ⟨j,hj,ij⟩:=va i hi
    exact Or.inr ⟨j,ij,star t ht j hj⟩
  have alt : v∈C ∨ v∈D := by
    have h:=cover v
    simp only [mem_union] at hv
    tauto
  rcases alt with z|z
  · exact next C D cc cd sc sd cover z
  exact next D C cd cc sd sc (fun i => by have := cover i;tauto) z

#print axioms pivot52
end LongReturns.Window55
