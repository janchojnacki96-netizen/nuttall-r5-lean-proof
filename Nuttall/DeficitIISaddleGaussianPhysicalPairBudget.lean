import Nuttall.DeficitIISaddleGaussianPhysicalWindowReflection
import Nuttall.DeficitIISaddleGaussianScaledBudget
import Nuttall.DeficitIISaddleGaussianExponentialFromTuning
import Nuttall.DeficitIISaddleGaussianUpperPhysicalAmplitude
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI TruncatedDeformation CurvedRoot PhaseGraphSlope
open scoped Topology ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- The two physical window masses satisfy one absolute Gaussian budget
at the same rank. No lower-window Taylor proof, division by the Gaussian
model, or assumption about the determinant denominator is used. -/
theorem eventually_d101_literal_pair_mass_budget
    (t₀ A M η J c P D L : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hη : 0 < η)
    (hJ : 0 < J) (hc : 0 < c) (hP : 0 ≤ P) :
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
      1/(2*J) ≤ κ.re → ρ ≤ 1 →
      e ≤ 1/16 → 1 ≤ S.b → S.b ≤ 3 →
      c13Scale (q:ℝ) ≤ e → c*e^3 ≤ w.re → w.re ≤ 1/4 →
      258 ≤ 4*(q:ℝ)*c*e^4 → w.im+W < S.b+26*e^2 →
      ‖f0‖ ≤ P →
      (∀ y ∈ Icc (-S.b) S.b, χ (-y) = χ y) →
      ∀ (p : ℕ) (Sact PLog : ℂ),
        (q:ℝ)*lam = (p:ℝ) →
        (c13Action e φ w).re = Sact.re →
        tempoLogAmplitude (q:ℝ) e Sact PLog ≤ D →
        -L ≤ PLog.re →
        let U := d74AmpCoeff 4 c
        let F := ‖c12Normalizer‖ * Real.exp (D+L) *
          ((3*U*c13Scale (q:ℝ)+2*P*ρ)*Real.sqrt (4*Real.pi*J) +
            P*(8*J*c13Scale (q:ℝ))*Real.sqrt (8*Real.pi*J))
        let ν := a51CentralDensity S q χ w
        let m := c14GaussMass q e φ w κ
        ‖c8Mass volume ν (c14Window q w.im)-m‖ ≤ F ∧
        ‖c8Mass volume ν (c14Window q (-w.im))-conj m‖ ≤ F := by
  intro B
  filter_upwards [eventually_d94_literal_upper_gaussian_mass t₀ A M η hA hM hη] with q Hq
  intro hq e₀ e lam r₀ S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
    H φ w κ bG W amp f0 ρ hBound hRadius hlo hhi hgap hI
    hκ hρ1 heTiny hb₁ hb₃ hScale hx hxCap hLarge hTop hf hEven
    p Sact PLog hp hAct hLog hPLog U F ν m
  have he₀ : 0 < e₀ := by
    change 0 < 1 / tempoPhysicalW q hq t₀
    exact one_div_pos.mpr (tempo_physicalW_pos q hq t₀)
  have he : 0 < e := (half_pos he₀).trans_le heLo
  have hxPos : 0 < w.re := (mul_pos hc (pow_pos he 3)).trans_le hx
  have hU : 0 ≤ U := by
    dsimp [U, d74AmpCoeff]
    positivity
  have hs : 0 ≤ c13Scale (q:ℝ) :=
    (c13_scale_pos (by exact_mod_cast hq)).le
  have hκPos : 0 < κ.re := (by positivity : 0 < 1/(2*J)).trans_le hκ
  have hAmpLocal := d96_amplitude_on_literal_upper_window q w hq he heTiny
    hc hb₁ hb₃ hScale hx hxCap hLarge hgap hTop
  have hUpper := Hq hq S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
    hBound hRadius hlo hhi hgap hI hκPos hρ1 (U*c13Scale (q:ℝ))
    (mul_nonneg hU hs) hAmpLocal
  have hUpper' : ‖c8Mass volume ν (c14Window q w.im)-m‖ ≤
      c14GaussBudget q e φ w κ (U*c13Scale (q:ℝ)) ρ := hUpper
  have hExp' := d99_gauss_exponential_from_tuned_log q e D L φ w Sact PLog
    hq he hAct hLog hPLog
  have hExp : ‖amp‖ ≤ Real.exp (D+L)*Real.sqrt (q:ℝ) :=
    hExp'.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one he.le (heSmall.trans (by norm_num)) (by norm_num)))
  have hBudget := d98_gauss_budget_from_scaled_remainder q e (Real.exp (D+L)) J P U ρ
    φ w κ hq (Real.exp_pos _).le hJ hP hU (mul_nonneg hη.le (sq_nonneg _))
    hρ1 hκ hf hExp
  have hMass := d97_literal_window_mass_conj q p (h:=S.h) (R:=S.R)
    hq he hu S.b_pos hxPos hp hEven hlo hhi hgap
  have hMass' : c8Mass volume ν (c14Window q (-w.im)) =
      conj (c8Mass volume ν (c14Window q w.im)) := hMass
  have hh : ‖c8Mass volume ν (c14Window q w.im)-m‖ ≤ F := hUpper'.trans hBudget
  exact ⟨hh, c12_reflected_mass_error _ _ m F hMass' hh⟩

end
end Nuttall.DeficitII
