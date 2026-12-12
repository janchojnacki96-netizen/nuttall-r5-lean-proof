import Nuttall.DeficitICauchyActualConjugateUpperTame
import Nuttall.DeficitICauchyArcNormalTraces

/-! Real-height reversal and the separate normalized Cauchy
orientation sign. No endpoint geometry is added here. -/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace Nuttall.DeficitI

/-- Height reversal changes the real first derivative sign, even
under the totalized derivative convention away from differentiability.
This global formula is useful at endpoints of a restricted measure. -/
theorem d8ReflectHeight_deriv (x : ℝ → ℝ) (u : ℝ) :
    deriv (fun y => x (-y)) u = -deriv x (-u) := by
  by_cases hx : DifferentiableAt ℝ x (-u)
  · exact (d8ReflectHeight_comp_hasDerivAt hx.hasDerivAt).deriv
  · have hx' : ¬ DifferentiableAt ℝ (fun y => x (-y)) u := by
      intro H
      have h0 : HasDerivAt (fun y => x (-y)) (deriv (fun y => x (-y)) u) (-(-u)) := by
        rw [neg_neg]
        exact H.hasDerivAt
      have h1 := d8ReflectHeight_comp_hasDerivAt (u := -u) h0
      have he : (fun y : ℝ => (fun t : ℝ => x (-t)) (-y)) = x := by
        funext y
        simp
      rw [he] at h1
      exact hx h1.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hx',deriv_zero_of_not_differentiableAt hx,neg_zero]

theorem d8ReflectHeight_comp_second_hasDerivAt
    {x : ℝ → ℝ} {u d : ℝ} (h : HasDerivAt (deriv x) d (-u)) :
    HasDerivAt (deriv (fun y => x (-y))) d u := by
  have H := (d8ReflectHeight_comp_hasDerivAt h).neg
  change HasDerivAt (fun y : ℝ => -(deriv x (-y))) (-(-d)) u at H
  have he : (fun y : ℝ => -(deriv x (-y))) = deriv (fun y => x (-y)) :=
    funext fun y => (d8ReflectHeight_deriv x y).symm
  rw [he,neg_neg] at H
  exact H

/-- Conjugating the normalized Cauchy coefficient brings its own
minus sign. An independent reversal of source direction cancels it. -/
theorem d8CauchyScale_conj (σ : ℂ) :
    conj (cauchyArcCauchyScale σ) = cauchyArcCauchyScale (-conj σ) := by
  simp only [cauchyArcCauchyScale,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_I,
    mul_neg,div_neg,neg_div]

end Nuttall.DeficitI
