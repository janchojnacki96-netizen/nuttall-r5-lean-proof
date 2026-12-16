import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIAiryD7Certificate

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open scoped ComplexConjugate Matrix
noncomputable section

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
  let U : Matˣ := N*Fhalf*(d7B0Unit ζ θ hz)⁻¹*
    d7CertificateAiryUnit ζ sector*(d7RightUnit ζ θ)⁻¹*Fhalf⁻¹
  have hU : (U : Mat) = d7PhysicalParametrix N Fhalf sector ζ θ := rfl
  change IsUnit (d7ShiftExit inside (d7PhysicalParametrix N Fhalf sector ζ θ) v)
  rw [← hU]
  cases h : inside
  · simpa only [d7ShiftExit,h,Bool.false_eq_true,if_false] using U.isUnit
  · simpa only [d7ShiftExit,h,if_true,Units.val_mul] using
      (U*d7CertificateShearUnit v).isUnit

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
