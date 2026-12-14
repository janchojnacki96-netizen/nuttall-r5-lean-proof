import Nuttall.DeficitIISaddleLiteralVerticalRate
import Nuttall.DeficitIISaddleVerticalErrorFromEndpoints

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Real height clearance implies both exact endpoint inequalities, with
no independently assumed rate formula for the literal upper phase. -/
theorem d88_literal_vertical_action_from_center_clearance
    {e lam r₀ A M q s : ℝ} (S : TempoA16Saddle e lam) (χ : ℝ → ℝ)
    (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α)
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (he : 0 < e) (hA : 0 ≤ A) (hM : 0 ≤ M) (hz : ‖z‖ ≤ A*e)
    (ht : |s| ≤ tempoSaddleWindowRadius (2*Real.log 2) e)
    (hq : 0 < q) (hs : |s| ≤ q ^ (-2/5 : ℝ))
    (hRight : S.a < (c18W S.a S.b z).re)
    (hClear : |s| < (c18W S.a S.b z).im - S.b)
    (hu : 0 < S.u) (hR : 0 < S.R)
    (hS : S.R = S.u+S.h) (hl : lam = S.h*(2/S.R+e))
    (hχc : ContinuousOn χ (Icc (-S.b) S.b))
    (hL : χ (-S.b) = S.a) (hRχ : χ S.b = S.a)
    (hχ : ∀ y ∈ Ioo (-S.b) S.b, S.a < χ y) :
    let B := 2*Real.log 2
    let r := tempoSaddleWindowRadius B e
    let H := tempoSaddleH S.a S.b S.u S.h S.R e
    let F := fun v : ℂ =>
      c13Action e (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (cartPoint S.a S.b + I*v)
    let J := (H (z^2) + 2*z^2*deriv H (z^2))/(2*I*z)
    z * H (z^2) = ((B*e : ℝ) : ℂ) →
    ‖H (z^2)‖ ≤ 2 →
    (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
    ((A+B)*e)^2 < r₀ →
    ‖(q:ℂ) * (F (z^2+(s:ℂ)) - F (z^2) + (s:ℂ)^2/2 * J)‖
      ≤ (2*((M*(A+B)+B)*e)/r^2) * q ^ (-1/5 : ℝ) := by
  have hRight' : S.a < (cartPoint S.a S.b + I*z^2).re := hRight
  have hAbove : S.b < (cartPoint S.a S.b + I*z^2).im := by
    change |s| < (cartPoint S.a S.b+I*z^2).im-S.b at hClear
    linarith only [hClear, abs_nonneg s]
  have hEnd : S.b < (cartPoint S.a S.b + I*(z^2+(s:ℂ))).im := by
    have hh : (cartPoint S.a S.b + I*(z^2+(s:ℂ))).im =
        (c18W S.a S.b z).im+s := by
      unfold c18W
      rw [mul_add, ← add_assoc, Complex.add_im]
      simp [Complex.mul_im]
    rw [hh]
    linarith only [hClear, neg_abs_le s]
  have hSolve : 2/S.R = 1+e*(Real.log S.u+1-(9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve
  exact d82_literal_vertical_action_of_physical_endpoints S χ α z disk
    hzre hsector he hA hM hz ht hq hs hRight' hAbove hEnd
    (d87_literal_vertical_phase_rate hu S.h_pos S.b_pos hR S.a_eq S.b_eq hS hl
      hSolve hχc hL hRχ hχ)

end
end Nuttall.DeficitII
