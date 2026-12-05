import Nuttall.MiddleSchurCoarseReplayHigh
import Nuttall.SchurCoarseSound
import Nuttall.MiddlePreciseSliceCutoffs
import Nuttall.MiddleParityRows
import Nuttall.ShiftDeterminantMargin

namespace Nuttall

open ScalarRankBlock (scalarLogBin logScale)

private theorem middleSchurHighCutoffsChecked :
    ∀ row ∈ middlePreciseSliceCutoffs,
    (row.1.firstRank ≤ 589 → 568 ≤ row.1.lastRank → row.1.cutoffHundredths ≤ 204) ∧
    (row.1.firstRank ≤ 611 → 590 ≤ row.1.lastRank → row.1.cutoffHundredths ≤ 205) ∧
    (row.1.firstRank ≤ 635 → 612 ≤ row.1.lastRank → row.1.cutoffHundredths ≤ 206) ∧
    (row.1.firstRank ≤ 649 → 636 ≤ row.1.lastRank → row.1.cutoffHundredths ≤ 207) := by
  native_decide

private theorem middleSchurHighLogsChecked :
    ∀ b ∈ [204,205,206,207], 2*b*logScale < 100*scalarLogBin (b-144) := by native_decide

private theorem schurHigh_lastActive_bound {b : ℕ} (hb : b ∈ [204,205,206,207]) {u : ℝ}
    (hu : u ≤ (b:ℝ)/100) : lastActiveTheta u ≤ b-145 := by
  have hb₀ : 204 ≤ b := by simp at hb; omega
  have hb₁ : b ≤ 207 := by simp at hb; omega
  have hl := scalarLogBin_bounds (ScalarRankBlock.scalarLogBins_checked (b-144)
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2
  have H := middleSchurHighLogsChecked b hb
  have H' : (2:ℝ)*b*logScale < 100*(scalarLogBin (b-144):ℝ) := by exact_mod_cast H
  have hL : 0 < (logScale:ℝ) := by norm_num [logScale]
  have hlt : 2*((b:ℝ)/100) < Real.log ((b-144:ℕ):ℝ) := by
    have H := H'.trans_le (mul_le_mul_of_nonneg_left hl.1 (by norm_num : (0:ℝ) ≤ 100))
    have h' : (2*((b:ℝ)/100))*(logScale:ℝ) < Real.log ((b-144:ℕ):ℝ)*(logScale:ℝ) := by
      linarith only [H]
    exact lt_of_mul_lt_mul_right h' hL.le
  apply lastActiveTheta_le_cutoff_index hu
  have h₂ := Real.exp_lt_exp.mpr hlt
  rw [Real.exp_log (by exact_mod_cast (show 0 < b-144 by omega))] at h₂
  rw [show (b-144:ℕ) = (b-145)+1 by omega,Nat.cast_add,Nat.cast_one] at h₂
  exact h₂

/-- The arithmetic replay certifies the zero-deficit Wronskian throughout
the inner slice for the high part of the lower middle ranks, off the knots. -/
theorem shiftedMomentWronskian_pos_highMiddleSchur
    {r : ℕ} (hr : 568 ≤ r) (hr' : r ≤ 649)
    (row : FiniteSliceCutoff × ℕ) (hrow : row ∈ middlePreciseSliceCutoffs)
    (h₁ : row.1.firstRank ≤ r) (h₂ : r ≤ row.1.lastRank)
    (u : ℝ) (hu : 0 < u) (hub : u ≤ row.1.cutoff)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian r r u := by
  by_cases hk : lastActiveTheta u < 2
  · have H := symmetric_margin_of_middle_initial (p:=r) (k:=r) (by omega)
      (by omega) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno
      (by simpa only [show 2*r-r+r-2 = r+r-2 by omega] using H)
  · let l := r-1
    have he : l+1 = r := by dsimp [l]; omega
    rw [← he]
    have hC := middleSchurHighCutoffsChecked row hrow
    have cut (b : ℕ) (hb : row.1.cutoffHundredths ≤ b) : u ≤ (b:ℝ)/100 := by
      exact hub.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by norm_num))
    by_cases hr₁ : r ≤ 589
    · have hB := schurHigh_lastActive_bound (b:=204) (by decide)
          (cut 204 (hC.1 (by omega) (by omega)))
      exact schur_coarseRange_sound (R:=568) (S:=589) (by decide) (by omega) (by omega)
        (by omega) (by omega) hB (by decide) hu hno schurCoarse_568_589_checked
    by_cases hr₂ : r ≤ 611
    · have hB := schurHigh_lastActive_bound (b:=205) (by decide)
          (cut 205 (hC.2.1 (by omega) (by omega)))
      exact schur_coarseRange_sound (R:=590) (S:=611) (by decide) (by omega) (by omega)
        (by omega) (by omega) hB (by decide) hu hno schurCoarse_590_611_checked
    by_cases hr₃ : r ≤ 635
    · have hB := schurHigh_lastActive_bound (b:=206) (by decide)
          (cut 206 (hC.2.2.1 (by omega) (by omega)))
      exact schur_coarseRange_sound (R:=612) (S:=635) (by decide) (by omega) (by omega)
        (by omega) (by omega) hB (by decide) hu hno schurCoarse_612_635_checked
    · have hB := schurHigh_lastActive_bound (b:=207) (by decide)
          (cut 207 (hC.2.2.2 (by omega) (by omega)))
      exact schur_coarseRange_sound (R:=636) (S:=649) (by decide) (by omega) (by omega)
        (by omega) (by omega) hB (by decide) hu hno schurCoarse_636_649_checked

#print axioms shiftedMomentWronskian_pos_highMiddleSchur

end Nuttall
