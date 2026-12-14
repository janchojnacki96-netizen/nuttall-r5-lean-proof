import Nuttall.DeficitIISaddleVerticalErrorFromClearance
import Nuttall.DeficitIILiteralUpperWindowMeasurable
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Apply the local action estimate on the actual finite C13 window.
The lower height clearance is produced by A57 from the same stationary
root and the physical scale, not assumed for the two endpoints. -/
theorem d89_literal_action_on_c13_window
    {e lam r₀ A M s : ℝ} (q : ℕ) (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ) (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α)
    (hData : A52StationaryData S χ z (2*Real.log 2))
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (he : 0 < e) (heSmall : e ≤ 1/4) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hz : ‖z‖ ≤ A*e) (hq : 0 < q)
    (ht : |s| ≤ tempoSaddleWindowRadius (2*Real.log 2) e)
    (hs : |s| ≤ c13Width (q:ℝ)) (hse : c13Scale (q:ℝ) ≤ e)
    (hV : ‖tempoSaddleH S.a S.b S.u S.h S.R e (z^2)-1‖ ≤ 1/16)
    (hRight : S.a < (c18W S.a S.b z).re)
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
    (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
    ((A+B)*e)^2 < r₀ →
    ‖(q:ℂ) * (F (z^2+(s:ℂ)) - F (z^2) + (s:ℂ)^2/2 * J)‖
      ≤ (2*((M*(A+B)+B)*e)/r^2) * (q:ℝ) ^ (-1/5 : ℝ) := by
  intro B r H F J hBound hRadius
  have hBLo : (4/3:ℝ) ≤ 2*Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  have hBHi : 2*Real.log 2 ≤ 2 := by
    linarith only [Real.log_two_lt_d9]
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hGap := (a57_actual_upper_window_subset S χ z q hq he heSmall
    hBLo hBHi hData hV hse).1
  change S.b+c13Width (q:ℝ) < (c18W S.a S.b z).im at hGap
  have hClear : |s| < (c18W S.a S.b z).im - S.b := by
    linarith only [hGap,hs]
  have hqwin : |s| ≤ (q:ℝ) ^ (-2/5 : ℝ) := by
    rwa [show (-2/5:ℝ) = -(2/5:ℝ) by ring, ← c13_width_eq hqR]
  change ‖H (z^2)-1‖ ≤ 1/16 at hV
  have hH : ‖H (z^2)‖ ≤ 2 := by
    calc
      _ = ‖(H (z^2)-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖H (z^2)-1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith only [hV]
  simpa only [Complex.ofReal_natCast] using d88_literal_vertical_action_from_center_clearance
    S χ α z disk hzre hsector he hA hM hz ht hqR hqwin
    hRight hClear hu hR hS hl hχc hL hRχ hχ
    hData.equation hH hBound hRadius

end
end Nuttall.DeficitII
