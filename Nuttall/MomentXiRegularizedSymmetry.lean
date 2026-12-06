import Nuttall.MomentXiRiemannCoefficients
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall

open Complex

/-- The extension is holomorphic everywhere, including at the former poles. -/
theorem differentiable_riemannXiRegularized : Differentiable ℂ riemannXiRegularized := by
  unfold riemannXiRegularized
  have hid : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
  have hone : Differentiable ℂ (fun _ : ℂ => (1 : ℂ)) := differentiable_const 1
  have hhalf : Differentiable ℂ (fun _ : ℂ => (1/2 : ℂ)) := differentiable_const (1/2)
  exact hhalf.add (((hid.mul (hid.sub hone)).mul differentiable_completedZeta₀).div_const 2)

theorem analyticAt_riemannXiRegularized (z : ℂ) : AnalyticAt ℂ riemannXiRegularized z :=
  differentiable_riemannXiRegularized.analyticAt z

/-- The completed-zeta symmetry persists through the regularization. -/
theorem riemannXiRegularized_one_sub (z : ℂ) :
    riemannXiRegularized (1-z) = riemannXiRegularized z := by
  rw [riemannXiRegularized, riemannXiRegularized, completedRiemannZeta₀_one_sub]
  ring

theorem riemannXiRegularized_centered_even :
    Function.Even (fun z : ℂ => riemannXiRegularized (1/2+z)) := by
  intro z
  change riemannXiRegularized (1/2 + -z) = riemannXiRegularized (1/2+z)
  rw [show (1/2:ℂ) + -z = 1 - (1/2+z) by ring, riemannXiRegularized_one_sub]

#print axioms analyticAt_riemannXiRegularized
#print axioms riemannXiRegularized_centered_even

end Nuttall
