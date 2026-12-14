import Nuttall.DeficitIISaddleUniformWindowAction
import Nuttall.DeficitIISaddlePhysicalTaylorBudget
import Nuttall.DeficitIILiteralUpperWindowMeasurable
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI TruncatedDeformation CurvedRoot PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The C13 remainder used by the complex Gaussian mass has exactly the
same sign and normalization as D91, with no second saddle chosen. -/
theorem d92_c13_remainder_exact (q : ℕ) (e a b : ℝ)
    (φ : ℂ → ℂ) (z J : ℂ) (s : ℝ) :
    let F := fun v : ℂ => c13Action e φ (cartPoint a b + I*v)
    c13Remainder q e φ (c18W a b z) ((q:ℂ)*J/2) s =
      (q:ℂ)*(F (z^2+(s:ℂ))-F (z^2)+(s:ℂ)^2/2*J) := by
  intro F
  have hw : c13Vertical (c18W a b z) s =
      cartPoint a b + I*(z^2+(s:ℂ)) := by
    unfold c13Vertical c18W
    ring
  unfold c13Remainder
  rw [hw]
  change ((q:ℂ)*(F (z^2+(s:ℂ))-F (z^2)) + ((q:ℂ)*J/2)*(s:ℂ)^2) = _
  ring

/-- Supplies the exact `hTaylor` input of C13 for the literal mass. -/
theorem eventually_d92_literal_c13_remainder
    (t₀ A M η : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hη : 0 < η) :
    let B := 2*Real.log 2
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      let e₀ := tempoPhysicalEps q hq t₀
      ∀ {e lam r₀ : ℝ} (S : TempoA16Saddle e lam)
        (χ : ℝ → ℝ) (α z : ℂ) (disk : C18Disk S.a S.b S.u S.h S.R lam e r₀ α),
      e₀/2 ≤ e → e ≤ 1/4 →
      A52StationaryData S χ z B →
      0 < z.re → |z.im| ≤ z.re →
      ‖z‖ ≤ A*e →
      ‖tempoSaddleH S.a S.b S.u S.h S.R e (z^2)-1‖ ≤ 1/16 →
      S.a < (c18W S.a S.b z).re →
      0 < S.u → 0 < S.R → S.R = S.u+S.h → lam = S.h*(2/S.R+e) →
      ContinuousOn χ (Icc (-S.b) S.b) →
      χ (-S.b) = S.a → χ S.b = S.a →
      (∀ y ∈ Ioo (-S.b) S.b, S.a < χ y) →
      let H := tempoSaddleH S.a S.b S.u S.h S.R e
      let φ := c18LiteralPhi S.a S.b S.u S.h S.R lam e χ
      let J := (H (z^2) + 2*z^2*deriv H (z^2))/(2*I*z)
      (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
      ((A+B)*e)^2 < r₀ →
      ∀ s ∈ c12Window (c13Width (q:ℝ)),
        ‖c13Remainder q e φ (c18W S.a S.b z) ((q:ℂ)*J/2) s‖ ≤ η*e₀^2 := by
  intro B
  filter_upwards [eventually_d91_literal_window_action_error t₀ A M η hA hM hη] with q Hq
  intro hq e₀ e lam r₀ S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
    H φ J hBound hRadius s hs
  have hSabs : |s| ≤ c13Width (q:ℝ) := by
    exact abs_le.mpr hs
  have hh := Hq hq S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ hBound hRadius s hSabs
  rw [d92_c13_remainder_exact]
  exact hh.le

end
end Nuttall.DeficitII
