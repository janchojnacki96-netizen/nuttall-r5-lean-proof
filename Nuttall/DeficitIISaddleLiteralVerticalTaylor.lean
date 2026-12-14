import Nuttall.DeficitIISaddleLiteralVerticalDerivative
import Nuttall.DeficitIIComplexTaylorConvexTrace

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Literal quadratic approximation on the convex physical trace only.
The bigger analytic disk controls derivatives of the rate, not values of the
literal action continued across the old contour. -/
theorem d78_literal_vertical_action_remainder
    {e lam r₀ r L : ℝ} (S : TempoA16Saddle e lam) (χ : ℝ → ℝ)
    (α z t : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α)
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (K : Set ℂ) (hK : Convex ℝ K) (hc : z^2 ∈ K) (htK : t ∈ K)
    (hr : 0 < r) (hL : 0 ≤ L) (ht : t ∈ closedBall (z^2) r)
    (hTrace : ∀ v ∈ K ∩ closedBall (z^2) r,
      v ∈ ball (z^2) (‖z‖^2/2) ∧ v ∈ ball (0:ℂ) r₀ ∧
        S.a < (cartPoint S.a S.b + I*v).re ∧
        S.b < (cartPoint S.a S.b + I*v).im)
    (hRate : ∀ w : ℂ, S.b < w.im →
      HasDerivAt (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (curvedRoot S.a S.b χ w * phaseM S.u S.h S.R e w) w) :
    let H := tempoSaddleH S.a S.b S.u S.h S.R e
    let B := (((2*Real.log 2*e : ℝ)) : ℂ)
    let G := tempoSaddleWindowRate H z B
    let F := fun v : ℂ =>
      c13Action e (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (cartPoint S.a S.b + I*v)
    z * H (z^2) = B →
    (∀ v ∈ ball (z^2) (3*r), AnalyticAt ℂ G v ∧ ‖G v‖ ≤ L) →
    ‖F t - F (z^2) - (t-z^2)^2/2 * (I * deriv G (z^2))‖
      ≤ (2*L/r^2) * ‖t-z^2‖^3 := by
  intro H B G F hStation hG
  have ha (v : ℂ) (hv : v ∈ K ∩ closedBall (z^2) r) :
      AnalyticAt ℂ G v := by
    apply (hG v ?_).1
    rw [mem_ball]
    have h := mem_closedBall.mp hv.2
    linarith
  refine d77_taylor_on_convex_trace F (fun v => I * G v)
    (fun v => I * deriv G v) (fun v => I * deriv (deriv G) v)
    K hK hc htK (by positivity) ht ?_ ?_ ?_ ?_ ?_
  · change I * tempoSaddleWindowRate H z B (z^2) = _
    rw [tempoSaddleWindowRate, tempoSaddleWindowRoot_center, hStation, sub_self, mul_zero]
  · intro v hv
    obtain ⟨hb, hsmall, hx, hy⟩ := hTrace v hv
    exact d76_literal_vertical_action_hasDerivAt S χ α z v disk hzre hsector
      hb hsmall hx hy hRate
  · intro v hv
    exact ((ha v hv).differentiableAt.hasDerivAt).const_mul I
  · intro v hv
    exact ((ha v hv).deriv.differentiableAt.hasDerivAt).const_mul I
  · intro v hv
    simpa [norm_mul, Complex.norm_I] using tempoSaddleWindow_cauchy_third G hr hG hv.2

end
end Nuttall.DeficitII
