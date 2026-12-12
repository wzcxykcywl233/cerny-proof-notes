import ThirteenFrontier

/-! A pair of cross-intersecting families of two-sets with two disjoint
edges in each has a unique common edge as soon as each has two adjacent
edges. Every adjacent pair in either family contains that edge. -/
namespace LongReturns.FourMoves
open Finset SixReturnMotion EdgeOrbitSix

theorem cover {X U V : Edge} (x : X.card=2) (uv : Disjoint U V)
    (xu : ¬Disjoint X U) (xv : ¬Disjoint X V) : X⊆U∪V := by
  obtain ⟨a,ax,au⟩:=not_disjoint_iff.mp xu
  obtain ⟨b,bx,bv⟩:=not_disjoint_iff.mp xv
  have ab : a≠b:=fun eq => disjoint_left.mp uv au (eq ▸ bv)
  have eq : ({a,b}:Edge)=X:=eq_of_subset_of_card_le
    (by simp [insert_subset_iff,ax,bx]) (by rw [card_pair ab,x])
  rw [←eq]
  simp [insert_subset_iff,au,bv]

theorem inside {X U V : Edge} (x : X.card=2) (u : U.card=2) (sub : X⊆U∪V)
    (ne : X≠U) : ¬Disjoint X V := by
  intro dis
  apply ne
  apply eq_of_subset_of_card_le _ (by omega)
  intro i hi
  exact (mem_union.mp (sub hi)).resolve_right (disjoint_left.mp dis hi)

theorem center {H F : Edge → Prop}
    (hc : ∀ T,H T → T.card=2) (fc : ∀ T,F T → T.card=2)
    (hd : ∃ U V,H U ∧ H V ∧ Disjoint U V)
    (fd : ∃ P Q,F P ∧ F Q ∧ Disjoint P Q)
    (cross : ∀ U V,H U → F V → ¬Disjoint U V)
    {A B C D : Edge} (ha : H A) (hb : H B) (ab : A≠B) (ab' : ¬Disjoint A B)
    (fc' : F C) (fd' : F D) (cd : C≠D) (cd' : ¬Disjoint C D) :
    ∃ T,(T=A ∨ T=B) ∧ (T=C ∨ T=D) ∧ ∀ Z,H Z → F Z → Z=T := by
  obtain ⟨U,V,hu,hv,uv⟩:=hd
  obtain ⟨P,Q,fp,fq,pq⟩:=fd
  have inH (X : Edge) (h : H X) : X⊆P∪Q :=
    cover (hc X h) pq (cross X P h fp) (cross X Q h fq)
  have inF (X : Edge) (h : F X) : X⊆U∪V :=
    cover (fc X h) uv (fun d => cross U X hu h d.symm) (fun d => cross V X hv h d.symm)
  have same (R S : Edge) (rh : H R) (sf : F S) (ru : R≠U) (rv : R≠V) (sp : S≠P) (sq : S≠Q) : R=S:=by
    have subR : R⊆U∪V:=(inH R rh).trans (union_subset (inF P fp) (inF Q fq))
    have subS : S⊆P∪Q:=(inF S sf).trans (union_subset (inH U hu) (inH V hv))
    have ur:=inside (hc R rh) (hc V hv) (show R⊆V∪U by rw [union_comm];exact subR) rv
    have vr:=inside (hc R rh) (hc U hu) subR ru
    have ps:=inside (fc S sf) (fc Q fq) (show S⊆Q∪P by rw [union_comm];exact subS) sq
    have qs:=inside (fc S sf) (fc P fp) subS sp
    obtain ⟨i,ir,is'⟩:=not_disjoint_iff.mp (cross R S rh sf)
    obtain ⟨X,hx,ix,xr,ux⟩ : ∃ X,H X ∧ i∉X ∧ ¬Disjoint R X ∧ (X=U ∨ X=V):=by
      by_cases h : i∈U
      · exact ⟨V,hv,disjoint_left.mp uv h,vr,Or.inr rfl⟩
      · exact ⟨U,hu,h,ur,Or.inl rfl⟩
    obtain ⟨Y,hy,iy,ys⟩ : ∃ Y,F Y ∧ i∉Y ∧ ¬Disjoint S Y:=by
      by_cases h : i∈P
      · exact ⟨Q,fq,disjoint_left.mp pq h,qs⟩
      · exact ⟨P,fp,h,ps⟩
    have singleton (T : Edge) (card : T.card=2) (it : i∈T)
        (tx : ¬Disjoint T X) (ty : ¬Disjoint T Y) : ∃ j,j∈X ∧ j∈Y ∧ T={i,j}:=by
      obtain ⟨j,jt,jx⟩:=not_disjoint_iff.mp tx
      have ij : i≠j:=fun h => ix (h ▸ jx)
      have eq : ({i,j}:Edge)=T:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,it,jt]) (by rw [card_pair ij,card])
      obtain ⟨z,zt,zy⟩:=not_disjoint_iff.mp ty
      rw [←eq,mem_insert,mem_singleton] at zt
      exact ⟨j,jx,(zt.resolve_left (fun h => iy (h ▸ zy))) ▸ zy,eq.symm⟩
    obtain ⟨j,jx,jy,r⟩:=singleton R (hc R rh) ir xr (cross R Y rh hy)
    obtain ⟨k,kx,ky,s⟩:=singleton S (fc S sf) is' (fun d => cross X S hx sf d.symm) ys
    have jk : j=k:=by
      by_contra ne
      have xx : ({j,k}:Edge)=X:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,jx,kx]) (by rw [card_pair ne,hc X hx])
      have yy : ({j,k}:Edge)=Y:=eq_of_subset_of_card_le
        (by simp [insert_subset_iff,jy,ky]) (by rw [card_pair ne,fc Y hy])
      have exy := xx.symm.trans yy
      have fx : F X := exy.symm ▸ hy
      rcases ux with rfl|rfl
      · exact cross V _ hv fx uv.symm
      · exact cross U _ hu fx uv
    rw [r,s,jk]
  have other {M N X Y : Edge} (mn : M≠N) (meet : ¬Disjoint M N) (d : Disjoint X Y) :
      ∃ T,(T=M ∨ T=N) ∧ T≠X ∧ T≠Y := by
    by_cases xm : M=X ∨ M=Y
    · by_cases xn : N=X ∨ N=Y
      · rcases xm with rfl|rfl <;> rcases xn with rfl|rfl <;> first | contradiction | exact (meet d.symm).elim
      · exact ⟨N,Or.inr rfl,fun h => xn (Or.inl h),fun h => xn (Or.inr h)⟩
    · exact ⟨M,Or.inl rfl,fun h => xm (Or.inl h),fun h => xm (Or.inr h)⟩
  obtain ⟨R,hr,ru,rv⟩:=other ab ab' uv
  obtain ⟨S,hs,sp,sq⟩:=other cd cd' pq
  have rh : H R:=by rcases hr with rfl|rfl <;> assumption
  have sf : F S:=by rcases hs with rfl|rfl <;> assumption
  have rs:=same R S rh sf ru rv sp sq
  refine ⟨R,hr,rs.symm ▸ hs,?_⟩
  intro Z hz fz
  have zu : Z≠U:=by rintro rfl; exact cross V _ hv fz uv.symm
  have zv : Z≠V:=by rintro rfl; exact cross U _ hu fz uv
  exact (same Z S hz sf zu zv sp sq).trans rs.symm


theorem obstruction {G : Set Perm}
    (reach : ∀i j,∃w : List G,(action G).evalFrom i w=j)
    (H F : Edge → Prop)
    (hc : ∀ T,H T → T.card=2) (fc : ∀ T,F T → T.card=2)
    (hd : ∃ U V,H U ∧ H V ∧ Disjoint U V)
    (fd : ∃ P Q,F P ∧ F Q ∧ Disjoint P Q)
    (cross : ∀ U V,H U → F V → ¬Disjoint U V)
    {A B C D : Edge} (ha : H A) (hb : H B) (ab : A≠B) (ab' : ¬Disjoint A B)
    (fc' : F C) (fd' : F D) (cd : C≠D) (cd' : ¬Disjoint C D)
    (forward : ∀ b : G,H (push b.val A) ∧ H (push b.val B))
    (backward : ∀ b : G,F (back b C) ∧ F (back b D)) : False := by
  obtain ⟨T,ht,tf,uniq⟩:=center hc fc hd fd cross ha hb ab ab' fc' fd' cd cd'
  have th : H T:=by rcases ht with rfl|rfl <;> assumption
  have keep (b : G) : push b.val T=T:=by
    have rev : F (back b T):=by rcases tf with rfl|rfl;exact (backward b).1;exact (backward b).2
    have re (U : Edge) : back b (push b.val U)=U:=by simp [back,push,image_image,Function.comp_def]
    have ne : push b.val A≠push b.val B:=by
      intro h
      exact ab ((re A).symm.trans ((congrArg (back b) h).trans (re B)))
    have meet : ¬Disjoint (push b.val A) (push b.val B):=by
      obtain ⟨z,za,zb⟩:=not_disjoint_iff.mp ab'
      exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem b.val za,mem_image_of_mem b.val zb⟩
    obtain ⟨R,hr,rf,_⟩:=center hc fc hd fd cross (forward b).1 (forward b).2 ne meet fc' fd' cd cd'
    have rh : H R:=by rcases hr with rfl|rfl;exact (forward b).1;exact (forward b).2
    have fr : F R:=by rcases rf with rfl|rfl <;> assumption
    have key:=uniq R rh fr
    rw [key] at hr
    have land : H (back b T):=by
      rcases hr with h|h
      · rw [h,re];exact ha
      · rw [h,re];exact hb
    have fixed:=uniq _ land rev
    exact back_inj b (by rw [re,fixed])
  have sizeT:=hc T th
  have proper : T≠univ:=by intro eq; rw [eq,card_univ,Fintype.card_fin] at sizeT;omega
  obtain ⟨x,hx,b,out⟩:=WeightedBallGrowth.full_can_leave (action G) reach T (card_pos.mp (by omega)) proper
  exact out (keep b ▸ (show (action G).step x b∈push b.val T from mem_image_of_mem _ hx))

#print axioms center
#print axioms obstruction
end LongReturns.FourMoves
