import Nuttall.DeficitIISaddleGaussianTaylorLogRate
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
theorem eventually_d104_literal_pair_log_rate
    (t₀ A M J c P D L : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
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
      let W := c13Width (q:ℝ)
      let f0 := w^(7/4:ℂ)
      (∀ v ∈ ball (0:ℂ) r₀, ‖H v‖ ≤ M) →
      ((A+B)*e)^2 < r₀ →
      χ (-S.b)+e^6 ≤ w.re → χ S.b+e^6 ≤ w.re →
      S.b+W < w.im →
      IntegrableOn (a51CentralDensity S q χ w) (c14Window q w.im) volume →
      1/(2*J) ≤ κ.re →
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
          ((3*U+2*P*d103TaylorCoeff A M B)*Real.sqrt (4*Real.pi*J) +
            P*(8*J)*Real.sqrt (8*Real.pi*J)) * (Real.log (q:ℝ))^3 * c13Scale (q:ℝ)
        let ν := a51CentralDensity S q χ w
        let m := c14GaussMass q e φ w κ
        ‖c8Mass volume ν (c14Window q w.im)-m‖ ≤ F ∧
        ‖c8Mass volume ν (c14Window q (-w.im))-conj m‖ ≤ F := by
  intro B
  have hB : 0 < B := by unfold B; positivity
  let T := d103TaylorCoeff A M B
  have hT : 0 ≤ T := by dsimp [T,d103TaylorCoeff]; positivity
  have hDecay :
      Tendsto (fun q : ℕ => Real.log (q:ℝ)^3/(q:ℝ)^(1/5:ℝ)) atTop (𝓝 0) :=
    (tempoSaddle_log_window_vanish 3 (alpha:=1/5) (by norm_num)).comp
      tendsto_natCast_atTop_atTop
  have hScaled :
      Tendsto (fun q : ℕ => T*(Real.log (q:ℝ)^3/(q:ℝ)^(1/5:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=T)).mul hDecay
  filter_upwards [eventually_d103_literal_taylor_log_rate t₀ A M hA hM,
    eventually_d103_physical_lambert_cap t₀, (tendsto_order.1 hScaled).2 1 zero_lt_one]
    with q Hq HL hSmall
  intro hq e₀ e lam r₀ S χ α z disk heLo heSmall
    hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
    H φ w κ W f0 hBound hRadius hlo hhi hgap hI
    hκ heTiny hb₁ hb₃ hScale hx hxCap hLarge hTop hf hEven
    p Sact PLog hp hAct hLog hPLog U F ν m
  have he₀ : 0 < e₀ := by
    change 0 < 1 / tempoPhysicalW q hq t₀
    exact one_div_pos.mpr (tempo_physicalW_pos q hq t₀)
  have he : 0 < e := (half_pos he₀).trans_le heLo
  have hxPos : 0 < w.re := (mul_pos hc (pow_pos he 3)).trans_le hx
  have hU : 0 ≤ U := by
    dsimp [U, d74AmpCoeff]
    positivity
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hs : 0 ≤ c13Scale (q:ℝ) := (c13_scale_pos hqR).le
  let ℓ := (Real.log (q:ℝ))^3
  have hℓ : 1 ≤ ℓ := one_le_pow₀ HL.1
  let ρ := T*ℓ*c13Scale (q:ℝ)
  have hρ : 0 ≤ ρ := mul_nonneg (mul_nonneg hT (zero_le_one.trans hℓ)) hs
  have hρ1 : ρ ≤ 1 := by
    have hScaleEq : c13Scale (q:ℝ) = ((q:ℝ)^(1/5:ℝ))⁻¹ := by
      unfold c13Scale
      rw [show (-1/5:ℝ) = -(1/5:ℝ) by ring, Real.rpow_neg hqR.le]
    change T*(Real.log (q:ℝ)^3/(q:ℝ)^(1/5:ℝ)) < 1 at hSmall
    unfold ρ ℓ
    rw [div_eq_mul_inv, ← mul_assoc] at hSmall
    simpa only [hScaleEq] using hSmall.le
  have hκPos : 0 < κ.re := (by positivity : 0 < 1/(2*J)).trans_le hκ
  have hAmpLocal := d96_amplitude_on_literal_upper_window q w hq he heTiny
    hc hb₁ hb₃ hScale hx hxCap hLarge hgap hTop
  have hTaylor : ∀ t ∈ c12Window W,
      ‖c13Remainder q e φ w ((q:ℂ)*κ/2) t‖ ≤ ρ := by
    intro t ht
    exact Hq hq S χ α z disk heLo heSmall
      hData hzre hsector hz hV hRight hu hR hS hl hχc hL hRχ hχ
      hBound hRadius t (abs_le.mpr ht)
  have hb := d93_c13_real_curvature_positive q hq H z hκPos
  have hLocalI : IntegrableOn (c13Density q e φ w) (c12Window W) volume :=
    d93_literal_upper_window_integrable S q χ w hlo hhi hgap hI
  have hRaw := c13_literal_mass_gaussian q e φ w κ hq hb (U*c13Scale (q:ℝ)) ρ
    (mul_nonneg hU hs) hρ hρ1 hAmpLocal hTaylor hLocalI
  have hw : cartPoint w.re w.im = w :=
    Complex.ext (cartPoint_re _ _) (cartPoint_im _ _)
  have hWi : 0 ≤ W := sq_nonneg _
  have hPos : 0 < w.im := by linarith only [hgap,hWi,S.b_pos]
  have hGap' : S.b+W < |w.im| := by simpa only [abs_of_pos hPos] using hgap
  have hTr := (c14_window_receipt q e S.b w.re w.im χ
    (c18LiteralG S.a S.b S.u S.h S.R lam e χ)
    (calibratedMellinLevel S.a S.u S.h S.R lam e)
    S.b_pos.le hlo hhi hGap').1
  change c8Mass volume ν (c14Window q w.im) =
    c13Mass q e φ (cartPoint w.re w.im) at hTr
  rw [hw] at hTr
  have hUpper' : ‖c8Mass volume ν (c14Window q w.im)-m‖ ≤
      c14GaussBudget q e φ w κ (U*c13Scale (q:ℝ)) ρ := by
    rw [hTr]
    exact hRaw
  have hExp' := d99_gauss_exponential_from_tuned_log q e D L φ w Sact PLog
    hq he hAct hLog hPLog
  have hExp : ‖Complex.exp ((q:ℂ)*c13Action e φ w)‖ ≤ Real.exp (D+L)*Real.sqrt (q:ℝ) :=
    hExp'.trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one he.le (heSmall.trans (by norm_num)) (by norm_num)))
  have hBudget := d98_gauss_budget_from_scaled_remainder q e (Real.exp (D+L)) J P U ρ
    φ w κ hq (Real.exp_pos _).le hJ hP hU hρ
    hρ1 hκ hf hExp
  have hMass := d97_literal_window_mass_conj q p (a:=S.a) (h:=S.h) (R:=S.R) (x:=w.re) (y:=w.im)
    hq he hu S.b_pos hxPos hp hEven hlo hhi hgap
  have hMass' : c8Mass volume ν (c14Window q (-w.im)) =
      conj (c8Mass volume ν (c14Window q w.im)) := hMass
  have hBudgetF :
      ‖c12Normalizer‖ * Real.exp (D+L) *
        ((3*U*c13Scale (q:ℝ)+2*P*ρ)*Real.sqrt (4*Real.pi*J) +
          P*(8*J*c13Scale (q:ℝ))*Real.sqrt (8*Real.pi*J)) ≤ F := by
    let s := c13Scale (q:ℝ)
    have hσ : s ≤ ℓ*s := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hℓ hs
    change ‖c12Normalizer‖ * Real.exp (D+L) *
        ((3*U*s+2*P*ρ)*Real.sqrt (4*Real.pi*J) +
          P*(8*J*s)*Real.sqrt (8*Real.pi*J)) ≤ _
    calc
      _ ≤ ‖c12Normalizer‖ * Real.exp (D+L) *
          ((3*U*(ℓ*s)+2*P*ρ)*Real.sqrt (4*Real.pi*J) +
            P*(8*J*(ℓ*s))*Real.sqrt (8*Real.pi*J)) := by gcongr
      _ = F := by dsimp only [F,ρ,T,ℓ,s]; ring
  have hh : ‖c8Mass volume ν (c14Window q w.im)-m‖ ≤ F :=
    hUpper'.trans (hBudget.trans hBudgetF)
  exact ⟨hh, c12_reflected_mass_error _ _ m F hMass' hh⟩

end
end Nuttall.DeficitII
