import Nuttall.MiddleParityRowData
import Nuttall.ShiftCriticalSplit

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- The first window with only the unshifted theta term needs no table. -/
theorem symmetric_margin_of_middle_initial {r p k : ℕ} {u : ℝ}
    (hr : 16 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hK : lastActiveTheta u < 2) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  let M := 2*r-p+k-2
  obtain ⟨hM,_,hN,_⟩ := parityDeficit_dimensionalBounds (R:=16) (by decide) hr hk hkp hpr
  have ha := lastActiveTheta_pos hu
  have hK₁ : lastActiveTheta u = 1 := by omega
  have hu₁ : u ≤ 1 := by
    apply le_cutoff_of_lastActiveTheta_lt hK
    have H := Real.add_one_le_exp (2:ℝ)
    norm_num at H ⊢
    linarith only [H]
  have hroot : Real.sqrt (Real.pi/16) ≤ 1/2 := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, (div_le_iff₀ (by norm_num : (0:ℝ) < 16)).2 ?_⟩
    linarith only [Real.pi_lt_four]
  rw [summedCorrectedShiftCore,activeThetaIndices_eq_Icc,hK₁]
  apply summedShiftCore_symmetric_margin_of_score (K:=1) (by decide)
  simp only [show Finset.Icc (2:ℕ) 1 = ∅ by decide,Finset.sum_empty,add_zero,
    thetaKnot,Nat.cast_one,Real.log_one,zero_div]
  refine (norm_firstScalarCorrected_term_le (r:=16) hM (by norm_num) (by exact_mod_cast hN)
    hu.le hu₁).trans_lt ?_
  linarith only [hroot]

theorem MiddleParityRow.margin_of_check (row : MiddleParityRow) {r p k b : ℕ} {u : ℝ}
    (hcheck : row.check = true) (hR : 0 < row.firstRank)
    (hcov : row.Covers r b) (hLast : row.lastIndex ≤ 12835)
    (hr : 16 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hdef : row.baseDeficit ≤ 2*r-p-k)
    (hu : 0 < u) (hub : u ≤ (b:ℝ)/100) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  by_cases h : lastActiveTheta u < 2
  · exact symmetric_margin_of_middle_initial hr hk hkp hpr hu h
  simp only [MiddleParityRow.check,Bool.and_eq_true] at hcheck
  obtain ⟨hcut,hcheck⟩ := hcheck
  have hub' : u ≤ (row.cutoffHundredths:ℝ)/100 := hub.trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hcov.2.2) (by norm_num))
  have hK := lastActiveTheta_le_cutoff_index hub' (scalarCutoffIndex_bounds hcut).2
  rw [summedCorrectedShiftCore,activeThetaIndices_eq_Icc]
  exact symmetric_margin_of_parityWindowCover hR hcov.1 hk hkp hpr hdef hu hub'
    (by omega) hK hLast hcheck
#print axioms MiddleParityRow.margin_of_check

end Nuttall
