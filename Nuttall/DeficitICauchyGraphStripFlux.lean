import Mathlib.Analysis.Complex.CauchyIntegral

/-!
Cauchy--Goursat in coordinates pulled back to a real rectangle. This is
useful for graph-sided regions cut from a piecewise analytic contour: only
the two *tangential* components of the parametrization enter the flux.
-/ 

open Complex MeasureTheory Set
open scoped Interval

namespace Nuttall.DeficitI

/-- If the mixed partials of a parametrization (Z) agree, the pullback
of (f(z) dz) is closed. No inverse chart or Jacobian formula is needed. -/
theorem cauchyPullbackRect_boundary_eq_zero
    (f : ℂ → ℂ) (Z U V : ℝ × ℝ → ℂ) (dZ dU dV : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ)
    (a b : ℝ) (hab : a ≤ b)
    (hC : ContinuousOn (f ∘ Z) (Icc 0 1 ×ˢ Icc a b))
    (hUC : ContinuousOn U (Icc 0 1 ×ˢ Icc a b))
    (hVC : ContinuousOn V (Icc 0 1 ×ˢ Icc a b))
    (hDf : ∀ x ∈ Ioo 0 1 ×ˢ Ioo a b, DifferentiableAt ℂ f (Z x))
    (hDZ : ∀ x ∈ Ioo 0 1 ×ˢ Ioo a b, HasFDerivAt Z (dZ x) x)
    (hDU : ∀ x ∈ Ioo 0 1 ×ˢ Ioo a b, HasFDerivAt U (dU x) x)
    (hDV : ∀ x ∈ Ioo 0 1 ×ˢ Ioo a b, HasFDerivAt V (dV x) x)
    (hX : ∀ x, dZ x (1, 0) = U x) (hY : ∀ x, dZ x (0, 1) = V x)
    (hMix : ∀ x, dV x (1, 0) = dU x (0, 1)) :
    ((∫ t in (0 : ℝ)..1, U (t, a) * f (Z (t, a))) -
      (∫ t in (0 : ℝ)..1, U (t, b) * f (Z (t, b)))) +
      (∫ y in a..b, V (1, y) * f (Z (1, y))) -
      (∫ y in a..b, V (0, y) * f (Z (0, y))) = 0 := by
  let D : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun x =>
    ((fderiv ℂ f (Z x)).restrictScalars ℝ).comp (dZ x)
  let A : ℝ × ℝ → ℂ := fun x => U x * f (Z x)
  let B : ℝ × ℝ → ℂ := fun x => V x * f (Z x)
  let dA : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun x =>
    (U x) • D x + (f (Z x)) • dU x
  let dB : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun x =>
    (V x) • D x + (f (Z x)) • dV x
  have hh (x : ℝ × ℝ) (hx : x ∈ Ioo 0 1 ×ˢ Ioo a b) :
      HasFDerivAt (fun x => f (Z x)) (D x) x :=
    (((hDf x hx).hasFDerivAt).restrictScalars ℝ).comp x (hDZ x hx)
  have DA (x : ℝ × ℝ) (hx : x ∈ Ioo 0 1 ×ˢ Ioo a b) : HasFDerivAt A (dA x) x := by
    simpa [A, dA, Pi.mul_def] using (hDU x hx).mul (hh x hx)
  have DB (x : ℝ × ℝ) (hx : x ∈ Ioo 0 1 ×ˢ Ioo a b) : HasFDerivAt B (dB x) x := by
    simpa [B, dB, Pi.mul_def] using (hDV x hx).mul (hh x hx)
  have closed (x : ℝ × ℝ) : dB x (1, 0) + (-dA x) (0, 1) = 0 := by
    simp only [dB, dA, D, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      hX, hY, hMix, smul_eq_mul]
    change V x * (fderiv ℂ f (Z x)) (U x) + f (Z x) * dU x (0, 1)
      + -(U x * (fderiv ℂ f (Z x)) (V x) + f (Z x) * dU x (0, 1)) = 0
    rw [show (fderiv ℂ f (Z x)) (U x) = U x * (fderiv ℂ f (Z x)) 1 by
      conv_lhs => rw [← mul_one (U x)]
      exact (fderiv ℂ f (Z x)).map_smul (U x) (1 : ℂ),
        show (fderiv ℂ f (Z x)) (V x) = V x * (fderiv ℂ f (Z x)) 1 by
          conv_lhs => rw [← mul_one (V x)]
          exact (fderiv ℂ f (Z x)).map_smul (V x) (1 : ℂ)]
    ring
  have H := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt B (-A) dB (fun x => -dA x)
    0 a 1 b (by simpa [B, Function.comp_def, uIcc_of_le hab, Pi.mul_def] using hVC.mul hC)
    (by simpa [A, Function.comp_def, uIcc_of_le hab, Pi.mul_def] using (hUC.mul hC).neg)
    (fun x hx => DB x (by simpa [hab] using hx))
    (fun x hx => (DA x (by simpa [hab] using hx)).neg)
    (by simpa only [closed] using (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ => (0 : ℂ)) _))
  simp only [closed, intervalIntegral.integral_zero, Pi.neg_apply, intervalIntegral.integral_neg] at H
  dsimp only [A, B] at H
  linear_combination -H

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.cauchyPullbackRect_boundary_eq_zero
