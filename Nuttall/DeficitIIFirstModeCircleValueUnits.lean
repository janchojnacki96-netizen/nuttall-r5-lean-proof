import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIAiryD7Certificate

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open scoped ComplexConjugate Matrix
noncomputable section

set_option maxHeartbeats 2400000

/-- The selected literal Airy matrix is a unit already from the
nonzero chart coordinate. Neither the quantitative matching bound
nor any determinant of a moment matrix is needed. -/
theorem firstMode_upper_circle_value_isUnit_of_chart_ne_zero
    {q ρ a b d : ℝ} {χ : ℝ → ℝ} {chart φ : ℂ → ℂ} {w : ℂ}
    (hq : 0 < q) (hl : chart w ≠ 0) :
    IsUnit (firstModeUpperCircleValue q ρ a b d χ chart φ w) := by
  classical
  let l := chart w
  let θ := l.arg
  let ζ := ((q^(2/3:ℝ):ℝ):ℂ)*l
  let sector := d7CircleTableSector θ
  let N := firstModeOuterUnit a b d χ w
  let Fhalf := firstModeHalfWeightUnit d w
  let v := d7ExitCoefficient (firstModePrefactor d w) (φ w) q
  let inside := decide (physicalSameRadiusExitWedge chart (cartPoint a b)
    Complex.I 1 (2*ρ) w)
  have hz : ζ ≠ 0 := mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne') hl
  have hAiry : IsUnit (physicalAiryMatrix ζ sector).det := by
    rw [physicalAiryMatrix_det]
    exact isUnit_one
  let A : Matˣ := ⟨physicalAiryMatrix ζ sector, (physicalAiryMatrix ζ sector)⁻¹,
    Matrix.mul_nonsing_inv _ hAiry, Matrix.nonsing_inv_mul _ hAiry⟩
  let U : Matˣ := N*Fhalf*(d7B0Unit ζ θ hz)⁻¹*A*(d7RightUnit ζ θ)⁻¹*Fhalf⁻¹
  have hU : (U : Mat) = d7PhysicalParametrix N Fhalf sector ζ θ := rfl
  change IsUnit (d7ShiftExit inside (d7PhysicalParametrix N Fhalf sector ζ θ) v)
  apply (Matrix.isUnit_iff_isUnit_det _).2
  rw [d7_exit_shift_det, ← hU]
  exact (Matrix.isUnit_iff_isUnit_det (U : Mat)).1 U.isUnit

/-- The lower field uses the same unit via the literal reflected matrix,
without reflecting any moment coefficients. -/
theorem firstMode_lower_circle_value_isUnit_of_chart_ne_zero
    {q ρ a b d : ℝ} {χ : ℝ → ℝ} {chart φ : ℂ → ℂ} {w : ℂ}
    (hq : 0 < q) (hl : chart (conj w) ≠ 0) :
    IsUnit (lowerParametrixReflection
      (firstModeUpperCircleValue q ρ a b d χ chart φ) w) := by
  obtain ⟨U,hU⟩ := firstMode_upper_circle_value_isUnit_of_chart_ne_zero
    (ρ:=ρ) (a:=a) (b:=b) (d:=d) (χ:=χ) (φ:=φ) hq hl
  refine ⟨d7ReflectionUnit false U, ?_⟩
  rw [d7ReflectionUnit_val,hU]
  calc
    _ = lowerParametrixReflection
        (firstModeUpperCircleValue q ρ a b d χ chart φ) (conj (conj w)) := by
      rw [lowerParametrixReflection_at_conj]
      simp [d7Reflection,d7ReflectionGauge,d7EntryConj]
    _ = _ := by rw [conj_conj]

end
end Nuttall.DeficitII
