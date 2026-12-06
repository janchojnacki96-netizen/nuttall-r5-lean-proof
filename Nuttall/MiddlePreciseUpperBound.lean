import Nuttall.FiniteSliceUpperBound
import Nuttall.MiddlePreciseSliceCutoffs
import Nuttall.ShiftDeterminantMargin
import Nuttall.ShiftedMomentWronskianAtKnots

namespace Nuttall

open scoped Matrix.Norms.L2Operator

/-- All middle ranks have a checked outer-slice bound. To finish the
strict signs it is enough to check the central Wronskians up to the
cutoff of the selected rows. -/
theorem signRegularWronskians_two_mul_of_middleCentralRows
    {r : ℕ} (hlo : 33 ≤ r) (hhi : r < 1312)
    (hkn : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r → r ≤ row.1.lastRank →
      ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → k < 2*r-p →
      ∀ u : ℝ, 0 < u → u ≤ row.1.cutoff → 0 < shiftedMomentWronskian (2*r-p) k u)
    (hoff : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r → r ≤ row.1.lastRank →
      ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r →
      ∀ u : ℝ, 0 < u → u ≤ row.1.cutoff →
      (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) →
      0 < shiftedMomentWronskian (2*r-p) k u) :
    signRegularWronskians (2*r) r := by
  obtain ⟨row,hrow,h₁,h₂,hcheck⟩ := exists_middlePreciseSliceCutoff hlo hhi
  apply signRegularWronskians_two_mul_of_finiteSlice_valid row.1
    (preciseFiniteSliceCutoff_sound hcheck) (by omega) h₂
  · exact hkn row hrow h₁ h₂
  · exact hoff row hrow h₁ h₂

/-- Join the two central checkers. Positive-deficit estimates suffice
at every knot; the Schur checker is needed only for p=k=r off the knots. -/
theorem signRegularWronskians_two_mul_of_middleLayerAndCorner
    {r : ℕ} (hlo : 33 ≤ r) (hhi : r < 1312)
    (hlayer : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r → r ≤ row.1.lastRank →
      ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → 1 ≤ 2*r-p-k →
      ∀ u : ℝ, 0 < u → u ≤ row.1.cutoff →
      ‖realMatrixSymmetricPart
        (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1)
    (hcorner : ∀ row ∈ middlePreciseSliceCutoffs, row.1.firstRank ≤ r → r ≤ row.1.lastRank →
      ∀ u : ℝ, 0 < u → u ≤ row.1.cutoff →
      (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) → 0 < shiftedMomentWronskian r r u) :
    signRegularWronskians (2*r) r := by
  apply signRegularWronskians_two_mul_of_middleCentralRows hlo hhi
  · intro row hrow h₁ h₂ p k hk hkp hpr hbefore u hu hub
    exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hbefore (by omega) hu
      (hlayer row hrow h₁ h₂ p k hk hkp hpr (by omega) u hu hub)
  · intro row hrow h₁ h₂ p k hk hkp hpr u hu hub hno
    by_cases h : 1 ≤ 2*r-p-k
    · exact shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hno
        (hlayer row hrow h₁ h₂ p k hk hkp hpr h u hu hub)
    · have hp : p = r := by omega
      have hk' : k = r := by omega
      subst p k
      have H := hcorner row hrow h₁ h₂ u hu hub hno
      rwa [show 2*r-r = r by omega]


#print axioms signRegularWronskians_two_mul_of_middleCentralRows

end Nuttall
