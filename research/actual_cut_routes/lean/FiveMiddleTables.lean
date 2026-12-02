import FivePointReturns
/-! From the original five-point tables, joint expansion radii at sizes two
and three cost at most eight permutations. All bit certificates use kernel reduction. -/
namespace FiveMiddleTables
open WeightedFiveCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
def choices : List (Nat × Nat) := [(3,5),(4,4),(5,3)]
def both (ws : List (List Nat)) (ij : Nat × Nat) :=
  winsRank ws[ij.1]! 2 &&& winsRank ws[ij.2]! 3
def covered (ws : List (List Nat)) := choices.foldl (fun x b => x ||| both ws b) 0 == fullmask
def Good (g : List (List Nat)) : Prop := ∃ ls : List (List Nat),ls.length=5 ∧
  (seed :: ls).IsChain (fun a b => validStep g a b=true) ∧ covered (seed :: ls)=true
theorem extract (ws : List (List Nat)) (w : Nat) (hw : w<125) (hc : covered ws=true) :
    ∃ i j : Nat,i+j≤8 ∧ i≤5 ∧ j≤5 ∧ (winsRank ws[i]! 2).testBit w=true ∧
      (winsRank ws[j]! 3).testBit w=true := by
  have eq : choices.foldl (fun x b => x ||| both ws b) 0 = fullmask := beq_iff_eq.mp hc
  have hb : (choices.foldl (fun x b => x ||| both ws b) 0).testBit w=true := by
    rw [eq]; exact (Nat.testBit_two_pow_sub_one 125 w).trans (decide_eq_true hw)
  rcases (bit_union choices _ _ _).mp hb with zero|⟨⟨i,j⟩,inside,bits⟩
  · simp at zero
  · have lim : i+j≤8 ∧ i≤5 ∧ j≤5 := by
      simp [choices] at inside
      rcases inside with h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    exact ⟨i,j,lim.1,lim.2.1,lim.2.2,by simpa [both] using bits⟩

theorem checked0 : Good g0 := by
  refine ⟨[l0_1,l0_2,l0_3,l0_4,l0_5], rfl, ?_, by decide⟩
  have h := verify0
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked1 : Good g1 := by
  refine ⟨[l1_1,l1_2,l1_3,l1_4,l1_5], rfl, ?_, by decide⟩
  have h := verify1
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked2 : Good g2 := by
  refine ⟨[l2_1,l2_2,l2_3,l2_4,l2_5], rfl, ?_, by decide⟩
  have h := verify2
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked3 : Good g3 := by
  refine ⟨[l3_1,l3_2,l3_3,l3_4,l3_5], rfl, ?_, by decide⟩
  have h := verify3
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked4 : Good g4 := by
  refine ⟨[l4_1,l4_2,l4_3,l4_4,l4_5], rfl, ?_, by decide⟩
  have h := verify4
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked5 : Good g5 := by
  refine ⟨[l5_1,l5_2,l5_3,l5_4,l5_5], rfl, ?_, by decide⟩
  have h := verify5
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked6 : Good g6 := by
  refine ⟨[l6_1,l6_2,l6_3,l6_4,l6_5], rfl, ?_, by decide⟩
  have h := verify6
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked7 : Good g7 := by
  refine ⟨[l7_1,l7_2,l7_3,l7_4,l7_5], rfl, ?_, by decide⟩
  have h := verify7
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked8 : Good g8 := by
  refine ⟨[l8_1,l8_2,l8_3,l8_4,l8_5], rfl, ?_, by decide⟩
  have h := verify8
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked9 : Good g9 := by
  refine ⟨[l9_1,l9_2,l9_3,l9_4,l9_5], rfl, ?_, by decide⟩
  have h := verify9
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked10 : Good g10 := by
  refine ⟨[l10_1,l10_2,l10_3,l10_4,l10_5], rfl, ?_, by decide⟩
  have h := verify10
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked11 : Good g11 := by
  refine ⟨[l11_1,l11_2,l11_3,l11_4,l11_5], rfl, ?_, by decide⟩
  have h := verify11
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked12 : Good g12 := by
  refine ⟨[l12_1,l12_2,l12_3,l12_4,l12_5], rfl, ?_, by decide⟩
  have h := verify12
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked13 : Good g13 := by
  refine ⟨[l13_1,l13_2,l13_3,l13_4,l13_5], rfl, ?_, by decide⟩
  have h := verify13
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked14 : Good g14 := by
  refine ⟨[l14_1,l14_2,l14_3,l14_4,l14_5], rfl, ?_, by decide⟩
  have h := verify14
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked15 : Good g15 := by
  refine ⟨[l15_1,l15_2,l15_3,l15_4,l15_5], rfl, ?_, by decide⟩
  have h := verify15
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked16 : Good g16 := by
  refine ⟨[l16_1,l16_2,l16_3,l16_4,l16_5], rfl, ?_, by decide⟩
  have h := verify16
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked17 : Good g17 := by
  refine ⟨[l17_1,l17_2,l17_3,l17_4,l17_5], rfl, ?_, by decide⟩
  have h := verify17
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked18 : Good g18 := by
  refine ⟨[l18_1,l18_2,l18_3,l18_4,l18_5], rfl, ?_, by decide⟩
  have h := verify18
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked19 : Good g19 := by
  refine ⟨[l19_1,l19_2,l19_3,l19_4,l19_5], rfl, ?_, by decide⟩
  have h := verify19
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked20 : Good g20 := by
  refine ⟨[l20_1,l20_2,l20_3,l20_4,l20_5], rfl, ?_, by decide⟩
  have h := verify20
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked21 : Good g21 := by
  refine ⟨[l21_1,l21_2,l21_3,l21_4,l21_5], rfl, ?_, by decide⟩
  have h := verify21
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked22 : Good g22 := by
  refine ⟨[l22_1,l22_2,l22_3,l22_4,l22_5], rfl, ?_, by decide⟩
  have h := verify22
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked23 : Good g23 := by
  refine ⟨[l23_1,l23_2,l23_3,l23_4,l23_5], rfl, ?_, by decide⟩
  have h := verify23
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked24 : Good g24 := by
  refine ⟨[l24_1,l24_2,l24_3,l24_4,l24_5], rfl, ?_, by decide⟩
  have h := verify24
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked25 : Good g25 := by
  refine ⟨[l25_1,l25_2,l25_3,l25_4,l25_5], rfl, ?_, by decide⟩
  have h := verify25
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked26 : Good g26 := by
  refine ⟨[l26_1,l26_2,l26_3,l26_4,l26_5], rfl, ?_, by decide⟩
  have h := verify26
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked27 : Good g27 := by
  refine ⟨[l27_1,l27_2,l27_3,l27_4,l27_5], rfl, ?_, by decide⟩
  have h := verify27
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked28 : Good g28 := by
  refine ⟨[l28_1,l28_2,l28_3,l28_4,l28_5], rfl, ?_, by decide⟩
  have h := verify28
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked29 : Good g29 := by
  refine ⟨[l29_1,l29_2,l29_3,l29_4,l29_5], rfl, ?_, by decide⟩
  have h := verify29
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked30 : Good g30 := by
  refine ⟨[l30_1,l30_2,l30_3,l30_4,l30_5], rfl, ?_, by decide⟩
  have h := verify30
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked31 : Good g31 := by
  refine ⟨[l31_1,l31_2,l31_3,l31_4,l31_5], rfl, ?_, by decide⟩
  have h := verify31
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked32 : Good g32 := by
  refine ⟨[l32_1,l32_2,l32_3,l32_4,l32_5], rfl, ?_, by decide⟩
  have h := verify32
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked33 : Good g33 := by
  refine ⟨[l33_1,l33_2,l33_3,l33_4,l33_5], rfl, ?_, by decide⟩
  have h := verify33
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked34 : Good g34 := by
  refine ⟨[l34_1,l34_2,l34_3,l34_4,l34_5], rfl, ?_, by decide⟩
  have h := verify34
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked35 : Good g35 := by
  refine ⟨[l35_1,l35_2,l35_3,l35_4,l35_5], rfl, ?_, by decide⟩
  have h := verify35
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked36 : Good g36 := by
  refine ⟨[l36_1,l36_2,l36_3,l36_4,l36_5], rfl, ?_, by decide⟩
  have h := verify36
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked37 : Good g37 := by
  refine ⟨[l37_1,l37_2,l37_3,l37_4,l37_5], rfl, ?_, by decide⟩
  have h := verify37
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked38 : Good g38 := by
  refine ⟨[l38_1,l38_2,l38_3,l38_4,l38_5], rfl, ?_, by decide⟩
  have h := verify38
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked39 : Good g39 := by
  refine ⟨[l39_1,l39_2,l39_3,l39_4,l39_5], rfl, ?_, by decide⟩
  have h := verify39
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked40 : Good g40 := by
  refine ⟨[l40_1,l40_2,l40_3,l40_4,l40_5], rfl, ?_, by decide⟩
  have h := verify40
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked41 : Good g41 := by
  refine ⟨[l41_1,l41_2,l41_3,l41_4,l41_5], rfl, ?_, by decide⟩
  have h := verify41
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked42 : Good g42 := by
  refine ⟨[l42_1,l42_2,l42_3,l42_4,l42_5], rfl, ?_, by decide⟩
  have h := verify42
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked43 : Good g43 := by
  refine ⟨[l43_1,l43_2,l43_3,l43_4,l43_5], rfl, ?_, by decide⟩
  have h := verify43
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked44 : Good g44 := by
  refine ⟨[l44_1,l44_2,l44_3,l44_4,l44_5], rfl, ?_, by decide⟩
  have h := verify44
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked45 : Good g45 := by
  refine ⟨[l45_1,l45_2,l45_3,l45_4,l45_5], rfl, ?_, by decide⟩
  have h := verify45
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked46 : Good g46 := by
  refine ⟨[l46_1,l46_2,l46_3,l46_4,l46_5], rfl, ?_, by decide⟩
  have h := verify46
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked47 : Good g47 := by
  refine ⟨[l47_1,l47_2,l47_3,l47_4,l47_5], rfl, ?_, by decide⟩
  have h := verify47
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked48 : Good g48 := by
  refine ⟨[l48_1,l48_2,l48_3,l48_4,l48_5], rfl, ?_, by decide⟩
  have h := verify48
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked49 : Good g49 := by
  refine ⟨[l49_1,l49_2,l49_3,l49_4,l49_5], rfl, ?_, by decide⟩
  have h := verify49
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked50 : Good g50 := by
  refine ⟨[l50_1,l50_2,l50_3,l50_4,l50_5], rfl, ?_, by decide⟩
  have h := verify50
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked51 : Good g51 := by
  refine ⟨[l51_1,l51_2,l51_3,l51_4,l51_5], rfl, ?_, by decide⟩
  have h := verify51
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked52 : Good g52 := by
  refine ⟨[l52_1,l52_2,l52_3,l52_4,l52_5], rfl, ?_, by decide⟩
  have h := verify52
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked53 : Good g53 := by
  refine ⟨[l53_1,l53_2,l53_3,l53_4,l53_5], rfl, ?_, by decide⟩
  have h := verify53
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked54 : Good g54 := by
  refine ⟨[l54_1,l54_2,l54_3,l54_4,l54_5], rfl, ?_, by decide⟩
  have h := verify54
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked55 : Good g55 := by
  refine ⟨[l55_1,l55_2,l55_3,l55_4,l55_5], rfl, ?_, by decide⟩
  have h := verify55
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked56 : Good g56 := by
  refine ⟨[l56_1,l56_2,l56_3,l56_4,l56_5], rfl, ?_, by decide⟩
  have h := verify56
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked57 : Good g57 := by
  refine ⟨[l57_1,l57_2,l57_3,l57_4,l57_5], rfl, ?_, by decide⟩
  have h := verify57
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked58 : Good g58 := by
  refine ⟨[l58_1,l58_2,l58_3,l58_4,l58_5], rfl, ?_, by decide⟩
  have h := verify58
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem checked59 : Good g59 := by
  refine ⟨[l59_1,l59_2,l59_3,l59_4,l59_5], rfl, ?_, by decide⟩
  have h := verify59
  simp only [Bool.and_eq_true] at h
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  tauto

theorem all_good (g : List (List Nat)) (hg : g∈listed) : Good g := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59

#print axioms all_good
end FiveMiddleTables
