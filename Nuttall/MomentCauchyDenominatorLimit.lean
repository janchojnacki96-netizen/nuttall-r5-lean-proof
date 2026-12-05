import Nuttall.MomentCauchyTail
import Nuttall.MomentCauchyScalarBound
import Mathlib.Topology.Algebra.GroupWithZero

namespace Nuttall

open scoped Topology
open Filter

/-- A uniform relative Cauchy estimate survives convergence of both
the normalized determinants and their comparison denominators.
Only the limiting denominator is required to be positive real. -/
theorem cauchy_realPart_pos_of_denominator_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {A D : ι → ℂ} {A₀ : ℂ} {D₀ q M k : ℝ}
    (hA : Tendsto A l (𝓝 A₀)) (hD : Tendsto D l (𝓝 (D₀:ℂ)))
    (hD₀ : 0<D₀) (hq : q<1) (hk : 12*M/(1-q)^2<k)
    (h : ∀ᶠ i in l,
      ‖A i-(D i)⁻¹‖ ≤ ‖(D i)⁻¹‖*Real.exp (-k*(1-q)/3+4*M/(1-q))) :
    0<A₀.re := by
  let e := Real.exp (-k*(1-q)/3+4*M/(1-q))
  have hD₀' : (D₀:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD₀.ne'
  have hInv : Tendsto (fun i => (D i)⁻¹) l (𝓝 ((D₀:ℂ)⁻¹)) :=
    (continuousAt_inv₀ hD₀').tendsto.comp hD
  have H := le_of_tendsto_of_tendsto (hA.sub hInv).norm (hInv.norm.mul_const e) h
  have hPos : 0<D₀⁻¹ := inv_pos.mpr hD₀
  rw [← Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos] at H
  exact realPart_pos_of_cauchy_error hPos (cauchy_threshold_exp_lt_one hq hk) H

#print axioms cauchy_realPart_pos_of_denominator_limit

end Nuttall
