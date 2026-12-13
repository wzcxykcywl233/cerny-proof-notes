import EightEdges

/-! A complete 3 by 4 product is unnecessary. A single row of degree
three suffices, together with two neighbours per attached vertex. -/
namespace LongReturns.Window55
open Finset OrbitWindow SaturatedRows ChromaticFive SplitEleven
open scoped Classical
variable {α Q : Type}

private theorem share {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ} {U B : Finset I}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (cu : Cell M e c l U) (cb : Cell M e c l B) (us : U.card≤3) (bs : B.card=4)
    (cost : R+7*(l+1)≤T) {x y t : I} (hx : x∈U) (hy : y∈B) (h : Blocked M e T x y)
    (near : 3≤(B.filter (Blocked M e R t)).card) :
    ∀ i∈U,∃ j, Blocked M e R i j ∧ Blocked M e R j t := by
  let S:=R+2*(l+1)
  let F:=B.filter (Blocked M e R t)
  have all:=spread entry cb cu (show S+(B.card-1)*(l+1)≤T by rw [bs];unfold S;omega) hy hx h.rev
  have pick (j : B) : ∃ i : U, Blocked M e S i.val j.val := by
    obtain ⟨i,iu,edge⟩:=all _ j.property
    exact ⟨⟨i,iu⟩,edge.rev⟩
  choose f hit using pick
  have repeatEdge : ∃ j k : B,f j=f k ∧ j≠k := by
    by_contra! sep
    have sz:=Fintype.card_le_of_injective f (fun i j eq => sep i j eq)
    rw [Fintype.card_coe,Fintype.card_coe] at sz
    omega
  obtain ⟨j,k,eq,ne⟩:=repeatEdge
  have edge:=hit k
  rw [←eq] at edge
  intro i hi
  let D:=action M e c l
  obtain ⟨v,vh⟩:=cu.2.2.2 (f j).val (f j).property i hi
  obtain ⟨w,out,wl⟩:=FiveWindow.short_exit D (f j).val (U.erase i)
    ⟨v,by change (action M e c l).evalFrom _ v∉U.erase i;rw [vh];exact notMem_erase _ _⟩
  rw [card_erase_of_mem hi] at wl
  have land : (action M e c l).evalFrom (f j).val w=i := by
    by_contra diff
    exact out (mem_erase.mpr ⟨diff,cellWord cu _ (f j).property w⟩)
  have both (q : B) (ed : Blocked M e S (f j).val q.val) : Blocked M e R i (D.evalFrom q.val w) := by
    have h' := pushHard entry (show R+2*(l+1)≤S by exact le_rfl) (show w.length≤2 by omega) ed
    rw [land] at h'
    exact h'
  have fresh : D.evalFrom j.val w∈F ∨ D.evalFrom k.val w∈F := by
    by_contra! no
    have p : ({D.evalFrom j.val w,D.evalFrom k.val w} : Finset I)⊆B\F :=
      insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨cellWord cb _ j.property w,no.1⟩,
        singleton_subset_iff.mpr (mem_sdiff.mpr ⟨cellWord cb _ k.property w,no.2⟩)⟩
    have diff : D.evalFrom j.val w≠D.evalFrom k.val w := by
      obtain ⟨g,ge⟩:=GenericHoles.eval_perm D (fun b => perm b.val b.property) w
      rw [ge,ge]
      exact fun h => ne (Subtype.ext (g.injective h))
    have z:=card_le_card p
    rw [card_pair diff,card_sdiff_of_subset (show F⊆B from filter_subset _ _)] at z
    unfold F at z
    omega
  rcases fresh with m|m
  · exact ⟨_,both j (hit j),(mem_filter.mp m).2.rev⟩
  · exact ⟨_,both k edge,(mem_filter.mp m).2.rev⟩

set_option maxHeartbeats 2000000 in
theorem pivot34 {M : DFA α Q} {a : α} {e : I→Q} {c : Q→I}
    (entry : ∀ q,M.step q a=e (c q)) {l R T : ℕ}
    (perm : ∀ u : List α,u.length≤l → Function.Injective (ret M e c u))
    (A B C D : Finset I) (ca : Cell M e c l A) (cb : Cell M e c l B)
    (cc : Cell M e c l C) (cd : Cell M e c l D)
    (sa : A.card=3) (sb : B.card=4) (sc : C.card=2) (sd : D.card=2)
    (cover : ∀ i,i∈A ∨ i∈B ∨ i∈C ∨ i∈D)
    (ac : Disjoint A C) (bc : Disjoint B C) (cost : R+7*(l+1)≤T)
    (cross : ∀ X : Finset I,X.Nonempty → X≠univ → ∃ i∈X,∃ j∉X,Blocked M e T i j)
    (h : ∃ i∈A,∃ j∈B,Blocked M e T i j) : ∃ x,∀ i,WithinThree M e R x i := by
  obtain ⟨x,hx,y,hy,edge⟩:=h
  obtain ⟨t,ht,near⟩:=threeNear entry perm ca cb sa sb cost hx hy edge
  let TwoSteps (i : I):= ∃ j,Blocked M e R i j ∧ Blocked M e R j t
  let Close (i : I):= Blocked M e R i t ∨ TwoSteps i
  have onA:=share entry perm ca cb sa.le sb cost hx hy edge near
  have onB (i) (hi : i∈B) : WithinThree M e R t i := by
    obtain ⟨j,hj,d⟩:=spread entry cb ca (show R+(B.card-1)*(l+1)≤T by rw [sb];omega) hy hx edge.rev i hi
    obtain ⟨z,m,n⟩:=onA j hj
    exact Or.inr ⟨j,z,d,m,n⟩
  have close (U : Finset I) (cu : Cell M e c l U) (su : U.card=2)
      (f : ∃ i∈U,∃ j∈A∪B,Blocked M e T i j) : ∀ i∈U,Close i := by
    obtain ⟨p,hp,q,hq,d⟩:=f
    rcases mem_union.mp hq with qa|qb
    · intro i hi
      obtain ⟨w,wl,wp,wq⟩:=productOrbit (action M e c l) U A (by rw [su,sa];decide)
        (fun g => perm g.val g.property) (cellStep cu) (cellStep ca) cu.2.2.2 ca.2.2.2 p hp q qa i hi t ht
      have z:=pushHard entry (show R+(U.card*A.card-1)*(l+1)≤T by rw [su,sa];omega) wl d
      rw [wp,wq] at z
      exact Or.inl z
    exact fun i hi => Or.inr (share entry perm cu cb (by omega) sb cost hp qb d near i hi)
  have mid : A∪B≠univ := by
    obtain ⟨i,hi⟩:=cc.1
    intro eq
    rcases mem_union.mp (show i∈A∪B from eq ▸ mem_univ _) with m|m
    · exact disjoint_left.mp ac m hi
    · exact disjoint_left.mp bc m hi
  obtain ⟨u,hu,v,hv,f⟩:=cross (A∪B) ⟨x,mem_union_left _ hx⟩ mid
  have outside (U V : Finset I) (cu : Cell M e c l U) (cv : Cell M e c l V)
      (su : U.card=2) (sv : V.card=2)
      (all : ∀ i,i∈A ∨ i∈B ∨ i∈U ∨ i∈V) (vu : v∈U) :
      ∀ i,WithinThree M e R t i := by
    have uc:=close U cu su ⟨v,vu,u,hu,f.rev⟩
    have pad (i) (z : Close i) : WithinThree M e R t i := by
      rcases z with m|m
      · exact Or.inr ⟨t,i,m,m.rev,m⟩
      · exact Or.inl m
    intro i
    rcases all i with m|m|m|m
    · exact Or.inl (onA i m)
    · exact onB i m
    · exact pad i (uc i m)
    obtain ⟨p,hp,q,hq,d⟩:=cross V cv.1 cv.2.1
    by_cases meet : q∈A∪B
    · exact pad i (close V cv sv ⟨p,hp,q,meet,d⟩ i m)
    have qu : q∈U := by
      have := all q
      simp only [mem_union] at meet
      tauto
    obtain ⟨j,hj,g⟩:=spread entry cv cu (show R+(V.card-1)*(l+1)≤T by rw [sv];omega) hp qu d i m
    rcases uc j hj with z|⟨s,r,b⟩
    · exact Or.inl ⟨j,g,z⟩
    · exact Or.inr ⟨j,s,g,r,b⟩
  have alt : v∈C ∨ v∈D := by
    have:=cover v
    simp only [mem_union] at hv
    tauto
  refine ⟨t,?_⟩
  rcases alt with m|m
  · exact outside C D cc cd sc sd cover m
  · exact outside D C cd cc sd sc (fun i => by have:=cover i;tauto) m
#print axioms pivot34
end LongReturns.Window55
