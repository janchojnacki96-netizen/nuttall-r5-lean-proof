import Nuttall.DeficitIISaddleLiteralVerticalTaylor

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Exact curvature and scaled full complex phase error on the same vertical trace. -/
theorem d79_literal_vertical_action_scaled_remainder
    {e lam r₀ r L q s : ℝ} (S : TempoA16Saddle e lam) (χ : ℝ → ℝ)
    (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α)
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (K : Set ℂ) (hK : Convex ℝ K) (hc : z^2 ∈ K) (htK : z^2 + (s:ℂ) ∈ K)
    (hr : 0 < r) (hL : 0 ≤ L) (ht : z^2 + (s:ℂ) ∈ closedBall (z^2) r)
    (hq : 0 < q) (hs : |s| ≤ q ^ (-2/5 : ℝ))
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
    let J := (H (z^2) + 2*z^2*deriv H (z^2))/(2*I*z)
    z * H (z^2) = B →
    AnalyticAt ℂ H (z^2) →
    (∀ v ∈ ball (z^2) (3*r), AnalyticAt ℂ G v ∧ ‖G v‖ ≤ L) →
    ‖(q:ℂ) * (F (z^2 + (s:ℂ)) - F (z^2) + (s:ℂ)^2/2 * J)‖
      ≤ (2*L/r^2) * q ^ (-1/5 : ℝ) := by
  intro H B G F J hStation hH hG
  have hz : z ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hzre
    exact (lt_irrefl _) hzre
  have hJ : deriv G (z^2) / I = J :=
    tempoSaddleWindow_curvature H hz hH
  have hDJ : deriv G (z^2) = J * I :=
    (div_eq_iff I_ne_zero).mp hJ
  have hF2 : I * deriv G (z^2) = -J := by
    rw [hDJ, show I * (J * I) = J * I^2 by ring, I_sq, mul_neg_one]
  have hR :=
    d78_literal_vertical_action_remainder S χ α z (z^2+(s:ℂ)) disk
      hzre hsector K hK hc htK hr hL ht hTrace hRate hStation hG
  change ‖F (z^2+(s:ℂ)) - F (z^2) -
    (z^2+(s:ℂ)-z^2)^2/2 * (I*deriv G (z^2))‖ ≤ _ at hR
  rw [hF2, show z^2+(s:ℂ)-z^2 = (s:ℂ) by ring] at hR
  apply tempoSaddle_q_window_remainder hq (by positivity) hs
  simpa only [mul_neg, sub_neg_eq_add, Complex.norm_real, Real.norm_eq_abs] using hR

end
end Nuttall.DeficitII
