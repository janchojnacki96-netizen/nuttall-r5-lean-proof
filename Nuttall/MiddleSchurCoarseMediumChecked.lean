import Nuttall.MiddleSchurCoarseMediumReplay0
import Nuttall.MiddleSchurCoarseMediumReplay1
import Nuttall.MiddleSchurCoarseMediumReplay2
import Nuttall.MiddleSchurCoarseMediumReplay3
import Nuttall.SchurCoarseSound
import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.ReverseSignRegularity

namespace Nuttall

open ScalarRankBlock (scalarLogBin logScale)

private def mediumCoarseRows : List MiddleSchurCoarseRow :=
  middleSchurCoarseMedium0 ++ middleSchurCoarseMedium1 ++
    middleSchurCoarseMedium2 ++ middleSchurCoarseMedium3

private theorem mediumCoarseRows_all : mediumCoarseRows.all MiddleSchurCoarseRow.check = true := by
  simp only [mediumCoarseRows,List.all_append,middleSchurCoarseMedium0_checked,
    middleSchurCoarseMedium1_checked,middleSchurCoarseMedium2_checked,
    middleSchurCoarseMedium3_checked,Bool.and_self]

private theorem mediumSchurCoverage_checked :
    ∀ x ∈ middlePreciseSliceCutoffs, 312 ≤ x.1.lastRank → x.1.firstRank ≤ 567 →
      ∃ s ∈ mediumCoarseRows, s.firstRank ≤ x.1.firstRank ∧ x.1.lastRank ≤ s.lastRank ∧
        x.1.cutoffHundredths ≤ s.cutoffHundredths ∧ 0 < s.firstRank ∧
        2 ≤ s.lastIndex+1 ∧ s.lastIndex ≤ 12835 ∧
        2*s.cutoffHundredths*logScale < 100*scalarLogBin (s.lastIndex+1) := by
  native_decide

private theorem mediumSchur_lastActive_bound {s : MiddleSchurCoarseRow} {u : ℝ}
    (hu : u ≤ (s.cutoffHundredths:ℝ)/100)
    (hK : 2 ≤ s.lastIndex+1) (hK' : s.lastIndex ≤ 12835)
    (hc : 2*s.cutoffHundredths*logScale < 100*scalarLogBin (s.lastIndex+1)) :
    lastActiveTheta u ≤ s.lastIndex := by
  have H := scalarLogBin_bounds (ScalarRankBlock.scalarLogBins_checked (s.lastIndex+1)
    (Finset.mem_Icc.mpr ⟨hK,by omega⟩)).2
  have hC : (2:ℝ)*s.cutoffHundredths*logScale < 100*(scalarLogBin (s.lastIndex+1):ℝ) := by
    exact_mod_cast hc
  have hlt : 2*((s.cutoffHundredths:ℝ)/100) < Real.log ((s.lastIndex+1:ℕ):ℝ) := by
    have H' := hC.trans_le (mul_le_mul_of_nonneg_left H.1 (by norm_num : (0:ℝ) ≤ 100))
    have h' : (2*((s.cutoffHundredths:ℝ)/100))*(logScale:ℝ) <
        Real.log ((s.lastIndex+1:ℕ):ℝ)*(logScale:ℝ) := by linarith only [H']
    exact lt_of_mul_lt_mul_right h' (by positivity)
  apply lastActiveTheta_le_cutoff_index hu
  have hB := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log (by positivity),Nat.cast_add,Nat.cast_one] at hB
  exact hB

theorem signRegularWronskians_two_mul_of_rank_312_to_567 {r : ℕ}
    (hr : 312 ≤ r) (hr' : r ≤ 567) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur (by omega) (by omega)
    middleParityRows_all_checked
  intro row hrow h₁ h₂ u hu hub hno
  by_cases hk : lastActiveTheta u < 2
  · have H := symmetric_margin_of_middle_initial (p:=r) (k:=r) (by omega)
      (by omega) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno
      (by simpa only [show 2*r-r+r-2 = r+r-2 by omega] using H)
  · obtain ⟨s,hs,hS₁,hS₂,hcut,hR,hK,hK',hL⟩ :=
      mediumSchurCoverage_checked row hrow (hr.trans h₂) (h₁.trans hr')
    have hC := List.all_eq_true.mp mediumCoarseRows_all s hs
    have hB : u ≤ (s.cutoffHundredths:ℝ)/100 :=
      hub.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcut) (by norm_num))
    let l := r-1
    have he : l+1 = r := by dsimp [l]; omega
    rw [← he]
    exact schur_coarseRange_sound (l:=l) hR (by rw [he]; exact hS₁.trans h₁) (by rw [he]; exact h₂.trans hS₂) (by omega)
      (by omega) (mediumSchur_lastActive_bound hB hK hK' hL) hK' hu hno hC

theorem kernelIntegrationOrder_le_two_mul_of_rank_312_to_567
    {r : ℕ} (hr : 312 ≤ r) (hr' : r ≤ 567) :
    kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_312_to_567 hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_rank_312_to_567
#print axioms kernelIntegrationOrder_le_two_mul_of_rank_312_to_567

end Nuttall
