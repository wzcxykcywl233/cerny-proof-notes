import TerminalTable
/-! The whole nonterminal part of the entrance image, used at once,
grows by D distinct physical points outside the terminal component. -/
namespace TerminalOutside
open Finset SaturatedRaw
open scoped Classical
variable {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q)

theorem excess (C : Finset Q) (cl : TerminalTable.closed M C) (v : List A) (D : ℕ)
    (z : Q) (zc : z∈C) (reach : ∀q,∃u : List A,M.evalFrom q u=z)
    (short : ∀u : List A,u.length≤D → (img M (v++u++v)).card=(img M v).card)
    (proper : C.image (fun q => M.evalFrom q v)≠img M v) :
    C.card-(C.image (fun q => M.evalFrom q v)).card≤Fintype.card Q-(img M v).card-D :=by
  classical
  let R:=img M v
  let T:=C.image (fun q => M.evalFrom q v)
  have sub : T⊆R:=image_subset_image (subset_univ C)
  have inner : T⊆C:=by intro q h;obtain ⟨x,hx,rfl⟩:=mem_image.mp h;exact cl _ hx v
  have outside : (R\T).Nonempty:=by
    obtain ⟨q,qr,qt⟩:=not_subset.mp (show ¬R⊆T from fun eq => proper (Subset.antisymm sub eq))
    exact ⟨q,mem_sdiff.mpr ⟨qr,qt⟩⟩
  have pay:=DepthPools.growing M (R\T) Cᶜ D (by
    intro q hq u ul
    obtain ⟨qr,qt⟩:=mem_sdiff.mp hq
    apply mem_compl.mpr
    intro qc
    have inj:=short u ul
    rw [List.append_assoc,MooreRawStrong.image_append,card_image_iff] at inj
    let f:=fun x => M.evalFrom x (u++v)
    have into : T.image f⊆T:=by
      intro y hy;obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
      have h:=mem_image_of_mem (fun x => M.evalFrom x v) (cl i (inner hi) u)
      simpa only [f,T,DFA.evalFrom_of_append] using h
    have eq : T.image f=T:=eq_of_subset_of_card_le into
      (by rw [card_image_of_injOn (show Set.InjOn f T from fun _ hi _ hj h => inj (sub hi) (sub hj) h)])
    have qt' : f q∈T:=by simpa only [f,T,DFA.evalFrom_of_append] using mem_image_of_mem (fun x => M.evalFrom x v) qc
    obtain ⟨i,hi,same⟩:=mem_image.mp (show f q∈T.image f by rw [eq];exact qt')
    exact qt (inj (sub hi) qr same ▸ hi))
    (by obtain ⟨q,hq⟩:=outside;obtain ⟨u,hu⟩:=reach q;exact ⟨q,hq,u,fun h => (mem_compl.mp h) (hu ▸ zc)⟩)
  rw [card_sdiff_of_subset sub,card_compl] at pay
  have tc:=card_le_card sub
  have tc':=card_le_card inner
  have cq:=card_le_univ C
  have rq:=card_le_univ R
  change C.card-T.card≤Fintype.card Q-R.card-D
  omega

#print axioms excess
end TerminalOutside
