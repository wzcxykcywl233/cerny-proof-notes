import DepthPools
import SaturatedRaw

/-! A genuinely closed whole fibre of a physical word v permits one
bounded forward prefix per remaining core point. The final v merges
all physical points collected in the fibre. -/
namespace ClosedFibreRoute
open Finset SaturatedRaw
variable {Q A : Type*} [Fintype Q] [DecidableEq Q]

theorem path (M : DFA A Q) (F : Finset Q) (q : Q) (reach : ∃ u : List A,M.evalFrom q u∈F) :
    ∃ u : List A,u.length≤Fintype.card Q-F.card ∧ M.evalFrom q u∈F := by
  classical
  by_contra! miss
  obtain ⟨u,hit⟩:=reach
  have cnt:=DepthPools.growing M {q} Fᶜ (Fintype.card Q-F.card) (by
    intro x h w wl;rw [mem_singleton.mp h];exact mem_compl.mpr (miss w wl)) (by
    exact ⟨q,mem_singleton_self _,u,fun h => mem_compl.mp h hit⟩)
  rw [card_singleton,card_compl] at cnt;omega

theorem collectAll (M : DFA A Q) (F : Finset Q) (closed : ∀ q∈F,∀ u : List A,M.evalFrom q u∈F)
    (reach : ∀ q,∃ u : List A,M.evalFrom q u∈F) (S : Finset Q) :
    ∃ w : List A,w.length≤(S\F).card*(Fintype.card Q-F.card) ∧ ∀ q∈S,M.evalFrom q w∈F := by
  classical
  generalize hd : (S\F).card=n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases done : S⊆F
    · exact ⟨[],by simp,fun _ h => done h⟩
    obtain ⟨x,xs,xf⟩:=not_subset.mp done
    obtain ⟨u,ul,hit⟩:=path M F x (reach x)
    let h (q : Q):=M.evalFrom q u
    let T:=S.image h
    have sub : T\F⊆((S\F).erase x).image h := by
      intro y hy;obtain ⟨yt,yf⟩:=mem_sdiff.mp hy
      obtain ⟨q,qs,rfl⟩:=mem_image.mp yt
      have qf : q∉F:=fun hf => yf (closed q hf u)
      have qx : q≠x:=fun eq => yf (eq ▸ hit)
      exact mem_image.mpr ⟨q,mem_erase.mpr ⟨qx,mem_sdiff.mpr ⟨qs,qf⟩⟩,rfl⟩
    have cap:=(card_le_card sub).trans card_image_le
    have fee:=card_erase_add_one (mem_sdiff.mpr ⟨xs,xf⟩ : x∈S\F)
    have smaller : (T\F).card<n := by omega
    obtain ⟨s,sl,endIn⟩:=ih _ smaller T rfl
    have units:=Nat.mul_le_mul_right (Fintype.card Q-F.card) (show (T\F).card+1≤n by omega)
    rw [Nat.succ_mul] at units
    refine ⟨u++s,by simp;omega,?_⟩
    intro q qs;rw [DFA.evalFrom_of_append];exact endIn _ (mem_image_of_mem _ qs)

theorem raw (M : DFA A Q) (v : List A) (F : Finset Q) (z : Q) (non : F.Nonempty)
    (closed : ∀ q∈F,∀ u : List A,M.evalFrom q u∈F) (land : ∀ q∈F,M.evalFrom q v=z)
    (reach : ∀ q,∃ u : List A,M.evalFrom q u∈F) :
    ∃ w : List A,M.IsSynchronizingWord w ∧
      w.length≤2*v.length+((img M v).card-1)*(Fintype.card Q-F.card) := by
  classical
  obtain ⟨x,xf⟩:=non
  let S:=img M v
  have cs : M.evalFrom x v∈S := mem_image_of_mem _ (mem_univ _)
  have cf:=closed x xf v
  have inBoth : M.evalFrom x v∈S∩F := mem_inter.mpr ⟨cs,cf⟩
  have one:=card_pos.mpr (show (S∩F).Nonempty from ⟨_,inBoth⟩)
  have le : (S\F).card≤S.card-1 := by rw [card_sdiff,inter_comm F S];omega
  have bound:=Nat.mul_le_mul_right (Fintype.card Q-F.card) le
  obtain ⟨s,sl,all⟩:=collectAll M F closed reach S
  refine ⟨(v++s)++v,⟨z,?_⟩,?_⟩
  · intro q;rw [DFA.evalFrom_of_append,DFA.evalFrom_of_append]
    exact land _ (all _ (mem_image_of_mem _ (mem_univ q)))
  · simp only [List.length_append];change _≤2*v.length+(S.card-1)*(Fintype.card Q-F.card);omega

#print axioms raw
end ClosedFibreRoute
