import Nuttall.PhiBargmannCoupledMass
import Nuttall.PhiBargmannScaledExpectation

namespace Nuttall

open MeasureTheory
open scoped ENNReal

/-- The nonnegative Gaussian mass satisfies the envelope at the manuscript radius. -/
theorem phiBargmann_scaledCoupledMass_le {q X : ℝ} (hq : 0 < q) (hX : 0 ≤ X) :
    let ρ := 9/(10*q)
    let A := -(q-1)*X
    let B := -(q-1)*Real.sqrt (X*ρ)
    let C := -(q*ρ)
    (∫⁻ x : ℝ×ℝ, ∫⁻ y : ℝ×ℝ,
      ENNReal.ofReal (Real.exp (2*A-(x.1^2+x.2^2)-(y.1^2+y.2^2)
        +2*B*(x.1+y.1)+2*C*(x.1*y.1-x.2*y.2)))) ≤
      ENNReal.ofReal (Real.pi^2*(9*Real.exp (-(q-q⁻¹)*X))) := by
  intro ρ A B C
  have Hρ : q*ρ = 9/10 := by
    dsimp [ρ]
    field_simp [hq.ne']
  have hC : |C| < 1 := by
    dsimp only [C]
    rw [Hρ]
    norm_num
  rw [bargmann_coupledPair_lintegral A B C hC]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (phiBargmann_scaledExpectation_le hq hX) (sq_nonneg _)

#print axioms phiBargmann_scaledCoupledMass_le

end Nuttall
