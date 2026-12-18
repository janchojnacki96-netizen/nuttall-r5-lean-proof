import Nuttall.DeficitICauchyActualStoppedHCircle
import Nuttall.DeficitINativeCircleAngleMemLp

/-! Realize the certified physical angular H rows on the same
native cells and in the same Euclidean row space as the stopped
circle sequential traces. No trace existence is asserted here. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open CurvedRoot LowerEndpointGraph OuterReflection Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 900000 in
theorem d8ActualStoppedH_circle_negativeBank_memLp
    (E : CauchyLensEndpointAssemblyData) (tip : Bool)
    (F : Bool → ℂ → ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ) (circle : ℝ)
    (hTip : E.chart.tip=d8CircleCenter a b tip)
    (hAxis : E.o=d8CircleRadial tip) (hRadius : E.ρ=ρ) :
    let γ := if tip then cauchyD8UpperCircle a b ρ else cauchyD8LowerCircle a b ρ
    let φ := fun w : ℂ => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
    let μ : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
    MemLp (fun θ : ℝ => S (γ θ) ᵥ* (P (γ θ))⁻¹) 2 μ →
    MemLp (fun θ : ℝ => S (γ θ) ᵥ* physicalMellinOuterModelInv a b d χ (γ θ)) 2 μ →
    ∀ i : Fin 24,
      let A := E.analyticSource (.inl i)
      let Bminus (s : ℝ) : D8Row := WithLp.toLp 2
        (if circle * (-1:ℝ)=1 then S (A.point s) ᵥ* (P (A.point s))⁻¹
         else S (A.point s) ᵥ* (N (A.point s))⁻¹)
      MemLp Bminus 2 (volume.restrict A.support) := by
  intro γ φ PU P S N μ hIn hOut i A Bminus
  have hInv (z : ℂ) : (N z)⁻¹=physicalMellinOuterModelInv a b d χ z := by
    have hU : (N z)⁻¹=(↑(actualD7OuterUnit a b d χ (deriv χ) z)⁻¹ : Mat) := by
      apply Matrix.inv_eq_left_inv
      exact (actualD7OuterUnit a b d χ (deriv χ) z).inv_val
    exact hU.trans (actualD7OuterUnit_value a b d χ (deriv χ) z).2
  by_cases hs : circle * (-1:ℝ)=1
  · have H := E.cell_memLp_row_of_D8_angular i (fun z => S z ᵥ* (P z)⁻¹)
      a b ρ tip hTip hAxis hRadius hIn
    simpa only [Bminus,if_pos hs] using H
  · have H := E.cell_memLp_row_of_D8_angular i
      (fun z => S z ᵥ* physicalMellinOuterModelInv a b d χ z)
      a b ρ tip hTip hAxis hRadius hOut
    simpa only [Bminus,if_neg hs,hInv] using H

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_circle_negativeBank_memLp
