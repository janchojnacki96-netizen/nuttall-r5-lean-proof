import Nuttall.DeficitIISaddleGaussianRemainderFromAction
import Nuttall.DeficitIILiteralUpperWindowAssembly
import Nuttall.DeficitIILiteralWindowTransport
import Nuttall.DeficitIINearRingHessian

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI TruncatedDeformation CurvedRoot PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Only need integrability on the actual C14 window, not of the entire
correction contour, to transport the Gaussian mass on the upper window. -/
theorem d93_literal_upper_window_integrable
    {e lam : ℝ} (S : TempoA16Saddle e lam) (q : ℕ) (χ : ℝ → ℝ) (w : ℂ)
    (hlo : χ (-S.b) + e^6 ≤ w.re) (hhi : χ S.b + e^6 ≤ w.re)
    (hgap : S.b + c13Width (q:ℝ) < w.im)
    (hI : IntegrableOn (a51CentralDensity S q χ w) (c14Window q w.im) volume) :
    IntegrableOn
      (c13Density q e (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ) w)
      (c12Window (c13Width (q:ℝ))) volume := by
  let G := c18LiteralG S.a S.b S.u S.h S.R lam e χ
  let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
  have hw : cartPoint w.re w.im = w := by
    apply Complex.ext
    · exact cartPoint_re _ _
    · exact cartPoint_im _ _
  have hs : 0 < w.im := by
    have hW : 0 ≤ c13Width (q:ℝ) := sq_nonneg _
    linarith only [hgap,hW,S.b_pos]
  have hgap' : S.b + c13Width (q:ℝ) < |w.im| := by
    simpa only [abs_of_pos hs] using hgap
  have hp := c14_translate_measure q w.im
  have hemb :
      MeasurableEmbedding (fun u : ℝ => w.im + u) :=
    (MeasurableEquiv.addLeft w.im).measurableEmbedding
  have hJ : IntegrableOn (fun u : ℝ => a51CentralDensity S q χ w (w.im + u))
      (c12Window (c13Width (q:ℝ))) volume :=
    (hp.integrable_comp_emb hemb).mpr hI
  refine hJ.congr_fun ?_ measurableSet_Icc
  intro u hu
  have hEq := c14_density_translate q e S.b w.re w.im χ G ell S.b_pos.le
    hlo hhi hgap' u hu
  rw [hw] at hEq
  exact hEq

/-- Translate positivity of the exact C40 Hessian into the coefficient
required by the Gaussian integral. The factor q/2 stays explicit. -/
theorem d93_c13_real_curvature_positive
    (q : ℕ) (hq : 0 < q) (H : ℂ → ℂ) (z : ℂ)
    (hκ : 0 < (c40Hessian H z).re) :
    0 < ((q:ℂ)*((H (z^2)+2*z^2*deriv H (z^2))/(2*I*z))/2).re := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hEq : (H (z^2)+2*z^2*deriv H (z^2))/(2*I*z) = c40Hessian H z := rfl
  rw [hEq]
  have hv : ((q:ℂ)*c40Hessian H z/2).re =
      ((q:ℝ)*(c40Hessian H z).re)/2 := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.mul_re]
    norm_num [Complex.inv_re, Complex.inv_im] <;> ring
  rw [hv]
  exact div_pos (mul_pos hqR hκ) (by norm_num)

end
end Nuttall.DeficitII
