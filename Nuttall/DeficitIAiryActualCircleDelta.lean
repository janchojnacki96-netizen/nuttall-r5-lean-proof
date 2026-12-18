import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIMellinActualExteriorRow

/-! The actual endpoint-circle jump field is a literal function of
the physical P and physical N inverse. A D7 record verifies its value
but is never used to choose which matrix the function takes. -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- The physical matching matrix before deciding which side is
plus. The lower P is the exact reflected upper field. -/
def actualD7CircleMatchingMatrix (q ρ a b d : ℝ) (χ : ℝ→ℝ)
    (chart φ : ℂ→ℂ) (lower : Bool) (v : ℂ) : Mat :=
  let PU := actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ
  let P := if lower then lowerParametrixReflection PU else PU
  P v*physicalMellinOuterModelInv a b d χ v

/-- Clockwise uses P N⁻¹; counterclockwise uses its inverse.
No witness selection enters this pointwise physical field. -/
def actualD7CircleDelta (q ρ a b d : ℝ) (χ : ℝ→ℝ)
    (chart φ : ℂ→ℂ) (lower ccw : Bool) (v : ℂ) : Mat :=
  let J := actualD7CircleMatchingMatrix q ρ a b d χ chart φ lower v
  (if ccw then J⁻¹ else J)-1

/-- Identifying a verified D7 record with the *same* literal
physical value. Both endpoints use one upper P and its already
prescribed reflected lower field, not separate model choices. -/
theorem actual_d7_circle_matchingMatrix_eq_paired
    {q ρ κ ε c K W M a b d : ℝ} {χ : ℝ→ℝ} {chart φ : ℂ→ℂ} {w : ℂ}
    (T : D7CircleTrace q ρ κ ε c K W M) (lower : Bool)
    (hNu : T.Nu=actualD7OuterUnit a b d χ (deriv χ) w)
    (hNl : T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w))
    (hPu : d7CircleUpper T=actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ w)
    (hPl : T.Pl=lowerParametrixReflection
      (actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ) (conj w)) :
    actualD7CircleMatchingMatrix q ρ a b d χ chart φ lower (if lower then conj w else w) =
      d7CircleMatching T lower := by
  have hInv (v : ℂ) :
      (↑(actualD7OuterUnit a b d χ (deriv χ) v)⁻¹ : Mat)=physicalMellinOuterModelInv a b d χ v :=
    (actualD7OuterUnit_value a b d χ (deriv χ) v).2
  cases lower
  · simp only [actualD7CircleMatchingMatrix,d7CircleMatching,Bool.false_eq_true,ite_false,
      hNu,hPu,hInv]
  · simp only [actualD7CircleMatchingMatrix,d7CircleMatching,ite_true,hNl,hPl,hInv]

/-- The physical circle delta equals the verified D7 jump minus I,
including the two orientations; matching is no new estimate. -/
theorem actual_d7_circle_delta_eq_paired
    {q ρ κ ε c K W M a b d : ℝ} {χ : ℝ→ℝ} {chart φ : ℂ→ℂ} {w : ℂ}
    (T : D7CircleTrace q ρ κ ε c K W M) (lower ccw : Bool)
    (hNu : T.Nu=actualD7OuterUnit a b d χ (deriv χ) w)
    (hNl : T.Nl=actualD7OuterUnit a b d χ (deriv χ) (conj w))
    (hPu : d7CircleUpper T=actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ w)
    (hPl : T.Pl=lowerParametrixReflection
      (actualD7UpperCircleValue q ρ a b d χ (deriv χ) chart φ) (conj w)) :
    actualD7CircleDelta q ρ a b d χ chart φ lower ccw (if lower then conj w else w) =
      d7CircleJump T lower ccw-1 := by
  rw [actualD7CircleDelta,actual_d7_circle_matchingMatrix_eq_paired T lower hNu hNl hPu hPl] <;> rfl

end

#print axioms Nuttall.DeficitI.actual_d7_circle_matchingMatrix_eq_paired
#print axioms Nuttall.DeficitI.actual_d7_circle_delta_eq_paired

end Nuttall.DeficitI
