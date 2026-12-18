import Nuttall.DeficitIISaddleVerticalConvexTrace

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Complex phase error with only the physical endpoint inequalities,
and no independently supplied convex trace. -/
theorem d82_literal_vertical_action_of_physical_endpoints
    {e lam r₀ A M q s : ℝ} (S : TempoA16Saddle e lam) (χ : ℝ → ℝ)
    (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α)
    (hzre : 0 < z.re) (hsector : |z.im| ≤ z.re)
    (he : 0 < e) (hA : 0 ≤ A) (hM : 0 ≤ M) (hz : ‖z‖ ≤ A*e)
    (ht : |s| ≤ tempoSaddleWindowRadius (2*Real.log 2) e)
    (hq : 0 < q) (hs : |s| ≤ q ^ (-2/5 : ℝ))
    (hRight : S.a < (cartPoint S.a S.b + I*z^2).re)
    (hAbove : S.b < (cartPoint S.a S.b + I*z^2).im)
    (hEnd : S.b < (cartPoint S.a S.b + I*(z^2+(s:ℂ))).im)
    (hRate : ∀ w : ℂ, S.b < w.im →
      HasDerivAt (c18LiteralPhi S.a S.b S.u S.h S.R lam e χ)
        (curvedRoot S.a S.b χ w * phaseM S.u S.h S.R e w) w) :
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
  obtain ⟨K,hK,hc,htK,hTrace⟩ :=
    d81_vertical_convex_trace S.a S.b (z^2) s hRight hAbove hEnd
  exact d80_literal_vertical_action_physical_radius S χ α z disk
    hzre hsector K hK hc htK he hA hM hz ht hq hs
    (fun v hv => hTrace v hv.1) hRate

end
end Nuttall.DeficitII
