import KernelSandwich

/-! Keep the negative current-rank term in every Pin charge. If each
physical compression joins every surviving fibre to at least one other
old fibre, the quadratic potential gives a saving across the entire route. -/
namespace KernelHalf
open Finset KernelTickets KernelSandwich
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R3
variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

private theorem physicalStep {k j x y : ℕ} (half : 2*j≤k) (kx : k≤x) (cost : y+k≤2*x) :
    3*j*y+2*k^2≤3*k*x+2*j^2 := by
  zify at *
  have first := mul_nonneg (show 0≤(k:ℤ)-2*j by omega) (show 0≤3*(x:ℤ)-2*k-j by omega)
  have second := mul_nonneg (show 0≤3*(j:ℤ) by positivity) (show 0≤2*(x:ℤ)-(y+k) by omega)
  nlinarith

theorem selected (M : DFA α Q) (Good : List α → Prop)
    (step : ∀ u,Good u → 2≤rank M u → ∃ z : List α,z.length≤Fintype.card Q-rank M u+1 ∧
      2*rank M (run u z)≤rank M u ∧ Good (run u z)) (v : List α) (known : Good v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 3*(w.length+Fintype.card Q+1)+2*(rank M v)^2≤
      3*rank M v*(v.length+Fintype.card Q+1)+2 := by
  let N:=Fintype.card Q
  have loop (k : ℕ) : ∀ u : List α,Good u → rank M u=k → ∃ w : List α,M.IsSynchronizingWord w ∧
      3*(w.length+N+1)+2*k^2≤3*k*(u.length+N+1)+2 := by
    induction k using Nat.strong_induction_on with
    | h k prev =>
      intro u gu r
      have kp : 0<k := r ▸ pos M u
      by_cases small : k≤1
      · have one : k=1 := by omega
        exact ⟨u,sync_of_one M (r.trans_le small),by rw [one];ring_nf;omega⟩
      obtain ⟨z,zl,half,good⟩:=step u gu (by omega)
      let w:=run u z
      have jp := pos M w
      have jh : 2*rank M w≤k := half.trans r.le
      obtain ⟨f,works,fl⟩:=prev (rank M w) (by omega) w good rfl
      have maxRank : rank M u≤N := (image M u).card_le_univ
      have yl : (w.length+N+1)+k≤2*(u.length+N+1) := by
        dsimp [w,run];simp only [List.length_append]
        change z.length≤N-rank M u+1 at zl;omega
      have pay:=physicalStep jh (show k≤u.length+N+1 by omega) yl
      exact ⟨f,works,by omega⟩
  exact loop _ v known rfl

theorem raw (M : DFA α Q) (hs : M.IsSynchronizing) (Good : List α → Prop)
    (closed : ∀ u,Good u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u → Good (run u z))
    (all : ∀ u,Good u → ∀ z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u →
      (unmerged (image M u) (next M u z)).card=0)
    (v : List α) (known : Good v) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 3*(w.length+Fintype.card Q+1)+2*(rank M v)^2≤
      3*rank M v*(v.length+Fintype.card Q+1)+2 := by
  apply selected M Good _ v known
  intro u gu need;obtain ⟨z,zl,less⟩:=choose M hs u need
  have bound:=double_le (image M u) (next M u z)
  rw [all u gu z zl less,Nat.add_zero,←actual] at bound
  exact ⟨z,zl,bound,closed u gu z zl less⟩

theorem empty (M : DFA α Q) (hs : M.IsSynchronizing)
    (all : ∀ u z : List α,z.length≤Fintype.card Q-rank M u+1 → rank M (run u z)<rank M u →
      (unmerged (image M u) (next M u z)).card=0) :
    ∃ w : List α,M.IsSynchronizingWord w ∧ 3*w.length+1≤(Fintype.card Q)^2 := by
  obtain ⟨w,works,bound⟩ := raw M hs (fun _ => True) (by simp) (fun u _ => all u) [] trivial
  have sz : rank M []=Fintype.card Q := by simp [rank,KernelSandwich.image]
  rw [sz] at bound
  simp only [List.length_nil,Nat.zero_add] at bound
  exact ⟨w,works,by nlinarith⟩

#print axioms selected
#print axioms empty
end KernelHalf
