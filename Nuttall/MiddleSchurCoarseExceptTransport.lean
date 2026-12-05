import Nuttall.SchurCoarseSound
import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.ReverseSignRegularity

namespace Nuttall

/-- A coarse certificate can cover every active-knot band outside a finite exception list.
Each exception uses an independent strict analytic inequality. -/
theorem signRegularWronskians_two_mul_of_coarseExcept
    {R S B K r : ℕ} (hR : 33 ≤ R) (hS : S < 650) (hr : R ≤ r) (hr' : r ≤ S)
    (hK : K ≤ 12835)
    (hCut : checkScalarCutoffIndex B K = true)
    (hCover : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r →
      r ≤ row.1.lastRank → row.1.cutoffHundredths ≤ B)
    (E : List ℕ)
    (hc : ((List.range' 2 (K-1)).filter (fun j => !(E.contains j))).all
      (fun j => schurCoarseCellCheck R S j (schurCoarseCache R)) = true)
    (special : ∀ u : ℝ, 0 < u → u ≤ (B:ℝ)/100 → lastActiveTheta u ∈ E →
      (∀ j : ℕ, 0 < j → u ≠ thetaKnot j) → 0 < shiftedMomentWronskian r r u) : signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur (hR.trans hr) (hr'.trans_lt hS)
    middleParityRows_all_checked
  intro row hrow h₁ h₂ u hu hub hno
  by_cases hk : lastActiveTheta u < 2
  · have H := symmetric_margin_of_middle_initial (p:=r) (k:=r) (by omega : 16 ≤ r)
      (by omega) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno
      (by simpa only [show 2*r-r+r-2=r+r-2 by omega] using H)
  · have hB : u ≤ (B:ℝ)/100 := hub.trans (div_le_div_of_nonneg_right
      (by exact_mod_cast hCover row hrow h₁ h₂) (by norm_num))
    have hKu := lastActiveTheta_le_cutoff_index hB (scalarCutoffIndex_bounds hCut).2
    by_cases hspecial : lastActiveTheta u ∈ E
    · exact special u hu hB hspecial hno
    · have hJ : lastActiveTheta u ∈ (List.range' 2 (K-1)).filter (fun j => !(E.contains j)) := by
        apply List.mem_filter.mpr
        exact ⟨by rw [List.mem_range'_1]; omega, by simpa using hspecial⟩
      have hcert := List.all_eq_true.mp hc _ hJ
      let l := r-1
      have he : l+1=r := by dsimp [l]; omega
      rw [← he]
      exact schur_coarseCell_sound (l:=l) (by omega) (by omega) (by omega) (by omega)
        (by omega) (hKu.trans hK) hu rfl hno hcert

#print axioms signRegularWronskians_two_mul_of_coarseExcept
end Nuttall
