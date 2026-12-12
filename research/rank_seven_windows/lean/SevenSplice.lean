import RankReuse
import WindowClosure

/-! A terminal component retaining rank seven can be entered in one
letter. A smaller rank leaves room for the general terminal splice. -/
namespace LongReturns.SevenSplice
open Finset
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1_H1_R1.CernyTerminalSplice
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1

theorem assemble {α Q : Type} [Fintype Q] [DecidableEq Q] (M : DFA α Q) (hs : M.IsSynchronizing)
    (a : α) (rank : (univ.image (fun x => M.step x a)).card≤7)
    (q : ℕ) (qlo : 20≤q) (qhi : q≤28) (lower : q≤Fintype.card Q)
    (hard : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=7 →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → q≤Fintype.card I → Fintype.card I≤27 →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length≤(Fintype.card I-1)^2)
    (core : ∀ {I : Type} [Fintype I] [DecidableEq I] (D : DFA α I), D.IsSynchronizing →
      (univ.image (fun x => D.step x a)).card=7 →
      (∀ x y,∃ w : List α,D.evalFrom x w=y) → Fintype.card I<q → (q-1)^2≤29*Fintype.card I-100 →
      ∃ w : List α,D.IsSynchronizingWord w ∧ w.length+1≤(q-1)^2) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ w.length≤(Fintype.card Q-1)^2 := by
  classical
  by_cases high : 28≤Fintype.card Q
  · exact LowWord.sevenLetter M hs high a rank
  have budget : 18*Fintype.card Q+1≤(Fintype.card Q-1)^2 := by
    have lo : 20≤Fintype.card Q := qlo.trans lower
    have hi : Fintype.card Q≤27 := by omega
    interval_cases h : Fintype.card Q <;> decide
  by_cases connected : ∀ x y,∃ w : List α,M.evalFrom x w=y
  · by_cases seven : (univ.image (fun x => M.step x a)).card=7
    · exact hard M hs seven connected lower (by omega)
    exact RankSixFromThirteen.square M hs a (by omega) (by omega)
  obtain ⟨D,d,closed,syncD,reachD⟩ := exists_terminal M hs
  have notAll : D≠univ := by
    intro all
    apply connected
    intro x y
    have mem (z : Q) : z∈D := by simp [all]
    obtain ⟨w,hw⟩ := reachD ⟨x,mem x⟩ ⟨y,mem y⟩
    exact ⟨w,by simpa only [restricted_eval] using congrArg Subtype.val hw⟩
  have lt : D.card<Fintype.card Q := by
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ D,notAll⟩)
  let R := restricted M D d closed
  let F := univ.image (fun x => M.step x a)
  let U := univ.image (fun x : D => R.step x a)
  have sub : U.image Subtype.val ⊆ F := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨b.val,mem_univ _,rfl⟩
  have count : (U.image Subtype.val).card=U.card := card_image_of_injective _ Subtype.val_injective
  have rankD : U.card≤7 := count ▸ (card_le_card sub).trans rank
  have size : Fintype.card D=D.card := Fintype.card_coe _
  by_cases seven : U.card=7
  · have eq : U.image Subtype.val=F := eq_of_subset_of_card_le sub (by rw [count,seven];exact rank)
    have enter (x : Q) : M.step x a∈D := by
      have mem : M.step x a∈F := mem_image_of_mem _ (mem_univ x)
      rw [←eq] at mem
      obtain ⟨b,_,hb⟩ := mem_image.mp mem
      exact hb ▸ b.property
    have get : ∃ w : List α,R.IsSynchronizingWord w ∧ w.length+1≤(Fintype.card Q-1)^2 := by
      by_cases large : q≤Fintype.card D
      · obtain ⟨w,hw,b⟩ := hard R syncD seven reachD large (by omega)
        have gap := Nat.pow_lt_pow_left (show Fintype.card D-1<Fintype.card Q-1 by omega)
          (show 2≠0 by decide)
        exact ⟨w,hw,by omega⟩
      have cap := Nat.pow_le_pow_left (show q-1≤Fintype.card Q-1 by omega) 2
      by_cases deep : (q-1)^2≤29*Fintype.card D-100
      · obtain ⟨w,hw,b⟩ := core R syncD seven reachD (by omega) deep
        exact ⟨w,hw,b.trans cap⟩
      have ge : 7≤Fintype.card D := seven ▸ U.card_le_univ
      obtain ⟨w,hw,b⟩ := LowWord.Reuse.seven R syncD ge [a] rankD
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,⟨y,hy⟩,b⟩ := get
    refine ⟨a::w,⟨y.val,fun x => ?_⟩,by simpa using b⟩
    simpa only [R,DFA.evalFrom_cons,restricted_eval] using congrArg Subtype.val (hy ⟨M.step x a,enter x⟩)
  have get : ∃ w : List α,R.IsSynchronizingWord w ∧
      1+7*(Fintype.card Q-D.card)+w.length≤(Fintype.card Q-1)^2 := by
    by_cases ge : 6≤Fintype.card D
    · obtain ⟨w,hw,b⟩ := LowWord.Reuse.six R syncD ge [a] (by change U.card≤6;omega)
      simp only [List.length_singleton] at b
      exact ⟨w,hw,by omega⟩
    obtain ⟨w,hw,b⟩ := CernyTerminalBudgets.small_power R syncD
    have upper : 2^(Fintype.card D)≤32 :=
      (Nat.pow_le_pow_right (by decide) (show Fintype.card D≤5 by omega)).trans (by decide)
    exact ⟨w,hw,by omega⟩
  obtain ⟨w,hw,b⟩ := get
  obtain ⟨v,_,_,word,price⟩ := splice_restricted M D d closed hs [a] 7 rank w hw
  exact ⟨[a]++v++w,word,price.trans (by simpa only [List.length_singleton] using b)⟩

#print axioms assemble
end LongReturns.SevenSplice
