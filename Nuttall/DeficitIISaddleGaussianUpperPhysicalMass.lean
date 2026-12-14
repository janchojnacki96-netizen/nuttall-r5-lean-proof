import Nuttall.DeficitIISaddleGaussianPhysicalInputs
import Nuttall.DeficitIISaddlePhysicalTaylorBudget
import Nuttall.DeficitIILiteralUpperWindowMeasurable
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI TruncatedDeformation CurvedRoot PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Complex Gaussian approximation on the actual upper saddle window of
the correction contour. The Taylor bound is supplied by D92, rather than
assumed for the whole window. The amplitude and Gaussian tail remain
separate in the conclusion. -/
theorem eventually_d94_literal_upper_gaussian_mass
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
      let w := c18W S.a S.b z
      let κ := c40Hessian H z
      let bG := (q:ℂ)*κ/2
      let W := c13Width (q:ℝ)
      let amp := Complex.exp ((q:ℂ)*c13Action e φ w)
      let f0 := w^(7/4:ℂ)
      let ρ := η*e₀^2
      (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
      ((A+B)*e)^2 < r₀ →
      χ (-S.b)+e^6 ≤ w.re → χ S.b+e^6 ≤ w.re →
      S.b+W < w.im →
      IntegrableOn (a51CentralDensity S q χ w) (c14Window q w.im) volume →
      0 < κ.re → ρ ≤ 1 →
      ∀ ηA : ℝ, 0 ≤ ηA →
      (∀ u ∈ c12Window W, ‖c13Amplitude q e w u-f0‖ ≤ ηA) →
      ‖c8Mass volume (a51CentralDensity S q χ w) (c14Window q w.im) -
        f0*amp/c12Half (4*(Real.pi:ℂ)*(q:ℂ)*κ)‖ ≤
        ‖c12Normalizer‖ * ‖amp‖ *
          (c12LocalError f0 ηA ρ * Real.sqrt (Real.pi/bG.re) +
          ‖f0‖ * Real.exp (-bG.re * W^2/2) * Real.sqrt (Real.pi/(bG.re/2))) := by
  intro B
  filter_upwards [eventually_d92_literal_c13_remainder t₀ A M η hA hM hη] with q Hq
  intro hq e₀ e lam r₀ S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
    H φ w κ bG W amp f0 ρ hBound hRadius hlo hhi hgap hI hκ hρ1 ηA hηA hAmp
  have hTaylor : ∀ u ∈ c12Window W, ‖c13Remainder q e φ w bG u‖ ≤ ρ :=
    Hq hq S χ α z disk heLo heSmall
      hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ hBound hRadius
  have hb : 0 < bG.re := d93_c13_real_curvature_positive q hq H z hκ
  have hLocalI : IntegrableOn (c13Density q e φ w) (c12Window W) volume :=
    d93_literal_upper_window_integrable S q χ w hlo hhi hgap hI
  have hρ : 0 ≤ ρ := mul_nonneg hη.le (sq_nonneg _)
  have hRaw := c13_literal_mass_gaussian q e φ w κ hq hb ηA ρ hηA hρ hρ1 hAmp hTaylor hLocalI
  have hw : cartPoint w.re w.im = w := by
    exact Complex.ext (cartPoint_re _ _) (cartPoint_im _ _)
  have hWi : 0 ≤ W := sq_nonneg _
  have hs : 0 < w.im := by linarith only [hgap,hWi,S.b_pos]
  have hGap' : S.b+W < |w.im| := by simpa only [abs_of_pos hs] using hgap
  have hTr := (c14_window_receipt q e S.b w.re w.im χ
    (c18LiteralG S.a S.b S.u S.h S.R lam e χ)
    (calibratedMellinLevel S.a S.u S.h S.R lam e)
    S.b_pos.le hlo hhi hGap').1
  change c8Mass volume (a51CentralDensity S q χ w) (c14Window q w.im) =
    c13Mass q e φ (cartPoint w.re w.im) at hTr
  rw [hw] at hTr
  rw [hTr]
  exact hRaw

end
end Nuttall.DeficitII
