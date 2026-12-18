import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitICauchyActualStoppedHUpperCapAnalytic

namespace Nuttall.DeficitII
open Nuttall.DeficitI CurvedRoot SzegoLocalTubeBound Airy Airy.Saddle
open Complex Set Filter
open scoped Matrix Topology
noncomputable section

/-- The signed outer matrix is analytic off its compact cut. Invert the
already verified inverse using the genuine outer unit, not a moment
matrix or an extra determinant hypothesis. -/
theorem firstModeOuterUnit_value_analyticAt
    {a b d Xr L η B G : ℝ} {χ : ℝ → ℝ} {U V W : Set ℂ} {w : ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hoff : w ∉ curvedCut b χ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => (↑(firstModeOuterUnit a b d χ z) : Mat) i j) w := by
  let A := firstModeOuterModelInv a b d χ
  have he (z : ℂ) : (↑(firstModeOuterUnit a b d χ z)⁻¹ : Mat) = A z :=
    firstModeOuterUnit_inverse a b d χ z
  have hd : (A w).det ≠ 0 := by
    rw [← he w]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 ((firstModeOuterUnit a b d χ w)⁻¹).isUnit).ne_zero
  have hA (i j : Fin 2) : AnalyticAt ℂ (fun z => A z i j) w :=
    firstModeOuterModelInv_analyticAt_signed HS hoff i j
  apply (d8AnalyticMatInverse_entry hA hd i j).congr
  exact Filter.Eventually.of_forall fun z => by
    have hu := Matrix.coe_units_inv ((firstModeOuterUnit a b d χ z)⁻¹)
    rw [inv_inv, he z] at hu
    exact congrArg (fun M : Mat => M i j) hu.symm

/-- Both literal half-weight projections are analytic on the signed
logarithm domain. The inverse uses the same unit, pointwise. -/
theorem firstModeHalfWeightUnit_entries_analyticAt
    {d : ℝ} (hd : 0 < d) {w : ℂ} (hw : w ∈ firstModeLogDomain d) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => (↑(firstModeHalfWeightUnit d z) : Mat) i j) w ∧
    AnalyticAt ℂ (fun z => (↑(firstModeHalfWeightUnit d z)⁻¹ : Mat) i j) w := by
  let f := fun z => Complex.exp (firstModeLog d z/2)
  have hf : AnalyticAt ℂ f w := ((firstModeLog_analyticOnNhd hd w hw).div_const (c := (2:ℂ))).cexp
  have hi : AnalyticAt ℂ (fun z => (f z)⁻¹) w := hf.inv (Complex.exp_ne_zero _)
  change AnalyticAt ℂ (fun z => d7Weight (f z) i j) w ∧
    AnalyticAt ℂ (fun z => d7WeightInverse (f z) i j) w
  fin_cases i <;> fin_cases j
  · exact ⟨hf,hi⟩
  · exact ⟨analyticAt_const,analyticAt_const⟩
  · exact ⟨analyticAt_const,analyticAt_const⟩
  · exact ⟨hi,hf⟩

end
end Nuttall.DeficitII
