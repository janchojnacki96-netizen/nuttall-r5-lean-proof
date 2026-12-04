import Nuttall.MomentXiThetaDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Nuttall

open Filter MeasureTheory Set
open scoped Topology

noncomputable def momentXiCosh (w t : ℝ) : ℝ := Real.cosh (w*t)
noncomputable def momentXiCoshDeriv (w t : ℝ) : ℝ := w*Real.sinh (w*t)

theorem momentXiCosh_hasDerivAt (w t : ℝ) :
    HasDerivAt (momentXiCosh w) (momentXiCoshDeriv w t) t := by
  have H := (Real.hasDerivAt_cosh (w*t)).comp t ((hasDerivAt_id t).const_mul w)
  convert H using 1
  · rfl
  · unfold momentXiCoshDeriv
    ring

theorem momentXiCoshDeriv_hasDerivAt (w t : ℝ) :
    HasDerivAt (momentXiCoshDeriv w) (w^2*momentXiCosh w t) t := by
  have H := ((Real.hasDerivAt_sinh (w*t)).comp t
    ((hasDerivAt_id t).const_mul w)).const_mul w
  convert H using 1
  · rfl
  · simp [momentXiCosh] <;> ring

private theorem xi_theta_tendsto_right_zero {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) :=
  (hf.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Two integrations by parts give the real xi normalization once
the integrability and infinity boundary estimates are supplied. -/
theorem momentXiTheta_integral_parts (w : ℝ)
    (hJ : IntegrableOn (fun t => momentXiCosh w t*momentXiTheta t) (Ioi 0))
    (hPhi : IntegrableOn (fun t => momentXiCosh w t*W5.Phi t) (Ioi 0))
    (hD : IntegrableOn (fun t => momentXiCoshDeriv w t*deriv momentXiTheta t) (Ioi 0))
    (hB₁ : Tendsto (fun t => momentXiCosh w t*deriv momentXiTheta t) atTop (𝓝 0))
    (hB₂ : Tendsto (fun t => momentXiCoshDeriv w t*momentXiTheta t) atTop (𝓝 0)) :
    8*(∫ t in Ioi (0:ℝ), momentXiCosh w t*W5.Phi t) =
      1/2+(w^2-1)*(∫ t in Ioi (0:ℝ), momentXiCosh w t*momentXiTheta t) := by
  let C := momentXiCosh w
  let S := momentXiCoshDeriv w
  let J := momentXiTheta
  have hC : Continuous C := (show Differentiable ℝ C from
    fun t => (momentXiCosh_hasDerivAt w t).differentiableAt).continuous
  have hS : Continuous S := (show Differentiable ℝ S from
    fun t => (momentXiCoshDeriv_hasDerivAt w t).differentiableAt).continuous
  have hJc : Continuous J := (show Differentiable ℝ J from
    fun t => (momentXiTheta_hasDerivAt t).differentiableAt).continuous
  have hJ'c : Continuous (deriv J) := (show Differentiable ℝ (deriv J) from
    fun t => (momentXiTheta_deriv_hasDerivAt t).differentiableAt).continuous
  have hzero₁ : Tendsto (C*deriv J) (𝓝[>] (0:ℝ)) (𝓝 (-(1/2:ℝ))) := by
    have H := xi_theta_tendsto_right_zero (hC.mul hJ'c)
    simpa [C,J,momentXiCosh,momentXiTheta_deriv_zero] using H
  have hzero₂ : Tendsto (S*J) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := xi_theta_tendsto_right_zero (hS.mul hJc)
    simpa [S,J,momentXiCoshDeriv] using H
  have e₁ (t : ℝ) : C t*(J t+8*W5.Phi t) = C t*J t+8*(C t*W5.Phi t) := by ring
  have e₂ (t : ℝ) : (w^2*C t)*J t = w^2*(C t*J t) := by ring
  have hi₁ : IntegrableOn (C*(fun t => J t+8*W5.Phi t)) (Ioi 0) := by
    change IntegrableOn (fun t => C t*(J t+8*W5.Phi t)) (Ioi 0)
    simp_rw [e₁]
    exact hJ.add (hPhi.const_mul 8)
  have hi₂ : IntegrableOn ((fun t => w^2*C t)*J) (Ioi 0) := by
    change IntegrableOn (fun t => (w^2*C t)*J t) (Ioi 0)
    simp_rw [e₂]
    exact hJ.const_mul (w^2)
  have H₁ := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => momentXiCosh_hasDerivAt w t)
    (fun t _ => momentXiTheta_deriv_hasDerivAt t) hi₁ hD hzero₁ hB₁
  change (∫ t in Ioi (0:ℝ), C t*(J t+8*W5.Phi t)) =
      0-(-(1/2:ℝ))-(∫ t in Ioi (0:ℝ), S t*deriv J t) at H₁
  have H₂' := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun t _ => momentXiCoshDeriv_hasDerivAt w t)
    (fun t _ => by rw [momentXiTheta_deriv]; exact momentXiTheta_hasDerivAt t)
    hD hi₂ hzero₂ hB₂
  change (∫ t in Ioi (0:ℝ), S t*deriv J t) =
      0-0-(∫ t in Ioi (0:ℝ), (w^2*C t)*J t) at H₂'
  simp_rw [e₁] at H₁
  simp_rw [e₂] at H₂'
  rw [integral_add hJ (hPhi.const_mul 8),integral_const_mul] at H₁
  rw [integral_const_mul] at H₂'
  change 8*(∫ t in Ioi (0:ℝ), C t*W5.Phi t) =
      1/2+(w^2-1)*(∫ t in Ioi (0:ℝ), C t*J t)
  linarith only [H₁,H₂']

#print axioms momentXiTheta_integral_parts

end Nuttall
