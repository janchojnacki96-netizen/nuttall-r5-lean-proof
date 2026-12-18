import Nuttall.DeficitIILiteralGaussianApplication
import Nuttall.DeficitIISaddleExpNormalization
import Nuttall.DeficitIISaddleWindowTaylor
import Nuttall.DeficitIIPhysicalTime
import Nuttall.DeficitIIPhaseDerivative20
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Uniform amplitude coefficient.
Stirling, displacement and higher modes. -/
def d74AmpCoeff (R c : ℝ) : ℝ :=
  let P := R^(7/4:ℝ)
  let L := (7/4:ℝ)*R^(3/4:ℝ)
  let C := (129/4)*P+L
  let T := 5/(2*c*Real.log (3/2))
  C+(P+C)*T

/-- Actual C13 amplitude error on the original
vertical saddle window.

The hypotheses are geometric and scalar.
No amplitude approximation is assumed. -/
theorem d74_literal_amplitude_linear
    (q : ℕ) (e c R : ℝ)
    (w : ℂ)
    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hR : 0 < R)
    (hscale : c13Scale (q:ℝ) ≤ e)
    (hx : c*e^3 ≤ w.re)
    (hlarge : 258 ≤ 4*(q:ℝ)*c*e^4)

    (hNorm :
      ‖w‖+c13Width (q:ℝ) ≤ R)

    (hHeight :
      1 ≤ w.im-c13Width (q:ℝ)) :

    ∀ u ∈ c12Window (c13Width (q:ℝ)),

      ‖c13Amplitude q e w u-
        w^(7/4:ℂ)‖ ≤

        d74AmpCoeff R c*c13Scale (q:ℝ) := by

  let σ := c13Scale (q:ℝ)
  let W := c13Width (q:ℝ)
  let d := 4*(q:ℝ)*e

  let P := R^(7/4:ℝ)
  let L := (7/4:ℝ)*R^(3/4:ℝ)
  let C := (129/4)*P+L
  let T := 5/(2*c*Real.log (3/2))

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hs : 0 < σ :=
    c13_scale_pos hqR

  have hs1 : σ ≤ 1 :=
    hscale.trans he1

  have hW : 0 ≤ W :=
    (c13_width_pos hqR).le

  have hWσ : W ≤ σ := by
    change σ^2 ≤ σ
    nlinarith only [
      mul_nonneg hs.le
        (sub_nonneg.mpr hs1)]

  have hd : 0 < d := by
    dsimp [d]
    positivity

  have hP : 0 ≤ P := by
    dsimp [P]
    positivity

  have hL : 0 ≤ L := by
    dsimp [L]
    positivity

  have hC : 0 ≤ C := by
    dsimp [C]
    positivity

  have hT : 0 ≤ T := by
    dsimp [T]
    positivity

  -- q*sigma^5 = 1 and sigma <= e.
  have hs3 : σ^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ hs.le hs1 3

  have hqs : 1 ≤ (q:ℝ)*e*σ := by
    calc
      1 = (q:ℝ)*σ^5 :=
        (c13_scale_identity hqR).symm
      _ = ((q:ℝ)*σ^2)*σ^3 := by ring
      _ ≤ ((q:ℝ)*σ^2)*1 :=
        mul_le_mul_of_nonneg_left
          hs3 (by positivity)
      _ = ((q:ℝ)*σ)*σ := by ring
      _ ≤ ((q:ℝ)*σ)*e :=
        mul_le_mul_of_nonneg_left
          hscale (by positivity)
      _ = _ := by ring

  intro u hu

  let v := c13Vertical w u

  have huW : |u| ≤ W :=
    abs_le.mpr hu

  have hvre : v.re = w.re := by
    simp [v,c13Vertical,Complex.mul_re]

  have hvim : v.im = w.im+u := by
    simp [v,c13Vertical,Complex.mul_im]

  have hxpos : 0 < w.re :=
    (mul_pos hc (pow_pos he 3)).trans_le hx

  have hvpos : 0 < v.re := by
    rw [hvre]
    exact hxpos

  have hdist : ‖v-w‖ = |u| := by
    rw [show v-w = I*(u:ℂ) by
          dsimp [v,c13Vertical]
          ring,
      norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]

  have hwn : ‖w‖ ≤ R := by
    linarith only [hNorm,hW]

  have hvn : ‖v‖ ≤ R := by
    have H := norm_add_le (v-w) w
    rw [sub_add_cancel,hdist] at H
    linarith only [H,huW,hNorm]

  have hvlow : 1 ≤ ‖v‖ := by
    have H := (abs_le.mp huW).1
    have hi : 1 ≤ v.im := by
      rw [hvim]
      linarith only [H,hHeight]
    exact hi.trans (Complex.im_le_norm v)

  -- One convex domain for the actual
  -- saddle and its displaced window point.
  let U :=
    {z : ℂ | 0 < z.re} ∩
      closedBall (0:ℂ) R

  have hU : Convex ℝ U :=
    (convex_halfSpace_re_gt 0).inter
      (convex_closedBall (0:ℂ) R)

  have hUn (z : ℂ) (hz : z ∈ U) :
      ‖z‖ ≤ R := by
    simpa only [
      mem_closedBall,dist_zero_right]
      using hz.2

  have hwU : w ∈ U :=
    ⟨hxpos,by simpa only [
      mem_closedBall,dist_zero_right]
      using hwn⟩

  have hvU : v ∈ U :=
    ⟨hvpos,by simpa only [
      mem_closedBall,dist_zero_right]
      using hvn⟩

  have hmove :
      ‖v^(7/4:ℂ)-w^(7/4:ℂ)‖ ≤ L*W := by

    have H :=
      c13_f0_lipschitz U R hU
        (fun z hz => hz.1) hUn
        w v hwU hvU

    rw [hdist] at H

    exact H.trans
      (mul_le_mul_of_nonneg_left huW hL)

  have hpow (z : ℂ) (hz : ‖z‖ ≤ R) :
      ‖z^(7/4:ℂ)‖ ≤ P := by

    rw [show (7/4:ℂ) =
        ((7/4:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_real]

    exact Real.rpow_le_rpow
      (norm_nonneg _) hz (by norm_num)

  have hlargeV : 32 ≤ d*‖v‖ := by

    calc
      32 ≤ 258 := by norm_num
      _ ≤ 4*(q:ℝ)*c*e^4 := hlarge
      _ = d*(c*e^3) := by
        dsimp [d]
        ring
      _ ≤ d*v.re :=
        mul_le_mul_of_nonneg_left
          (by rw [hvre]; exact hx) hd.le
      _ ≤ d*‖v‖ :=
        mul_le_mul_of_nonneg_left
          (Complex.re_le_norm v) hd.le

  -- Stirling error is O(sigma), rather than
  -- merely a uniform bound.
  have hInv :
      129/(d*‖v‖) ≤ (129/4)*σ := by

    have hden : 0 < d*‖v‖ := by
      linarith only [hlargeV]

    apply (div_le_iff₀ hden).mpr

    have H :
        1 ≤ ((q:ℝ)*e*σ)*‖v‖ :=
      hqs.trans
        (le_mul_of_one_le_right
          (by positivity) hvlow)

    calc
      129 ≤ 129*(((q:ℝ)*e*σ)*‖v‖) := by
        nlinarith only [H]
      _ = _ := by
        dsimp [d]
        ring

  have hTail :
      ‖c13RelativeTail d v‖ ≤ T*σ :=
    c13_relative_tail_linear
      q e c w.re σ v
      hq hc hs hscale
      (c13_scale_identity hqR)
      hx hvre.ge
      (by linarith only [hlarge])

  let E := P*(129/(d*‖v‖))+L*W

  have hE : E ≤ C*σ := by
    calc
      _ ≤ P*((129/4)*σ)+L*σ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hInv hP)
          (mul_le_mul_of_nonneg_left hWσ hL)
      _ = _ := by dsimp [C]; ring

  have hEcap : E ≤ C :=
    hE.trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hs1 hC)

  have hActual :=
    c13_literal_amplitude_error
      d w v P L W (T*σ)
      hd hvpos.le hlargeV
      (hpow v hvn) hmove hTail

  change ‖c13Amplitude q e w u-
      w^(7/4:ℂ)‖ ≤
      E+(‖w^(7/4:ℂ)‖+E)*(T*σ)
    at hActual

  calc
    _ ≤ E+(‖w^(7/4:ℂ)‖+E)*(T*σ) :=
      hActual
    _ ≤ C*σ+(P+C)*(T*σ) :=
      add_le_add hE
        (mul_le_mul_of_nonneg_right
          (add_le_add (hpow w hwn) hEcap)
          (by positivity))
    _ = _ := by
      dsimp [d74AmpCoeff,P,L,C,T,σ]
      ring

/-- The amplitude contribution to the C13
mass budget, at exact physical curvature.

The absolute exponential is retained until
tempoSaddle_exp_abs_normalized is invoked. -/
theorem d74_amplitude_mass_normalized
    (q e e₀ μ C Hmax pmin : ℝ)
    (A P Q : ℂ)
    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (he₀ : 0 < e₀)
    (hhalf : e₀/2 ≤ e)
    (hμ : 0 < μ)
    (hQ : μ ≤ Q.re)
    (hC : 0 ≤ C)
    (hpmin : 0 < pmin)
    (hP : pmin ≤ ‖P‖)

    (hH :
      tempoLogAmplitude q e A
        (Complex.log P) ≤ Hmax) :

    let σ := c13Scale q

    let bG := (q:ℂ)*Q/2

    let Eamp :=
      ‖c12Normalizer‖ *
      ‖Complex.exp ((q:ℂ)*A)‖ *
        (C*σ*Real.sqrt (Real.pi/bG.re))

    let K :=
      ‖c12Normalizer‖*C*
        Real.exp Hmax/pmin *
          Real.sqrt (2*Real.pi/μ)

    Eamp/e^2/e₀^2 ≤
      2*K*(σ/e₀^3) := by

  intro σ bG Eamp K

  have hPn : P ≠ 0 :=
    norm_pos_iff.mp (hpmin.trans_le hP)

  have hExact :=
    tempoSaddle_exp_abs_normalized
      hq he hPn
      (show
        tempoLogAmplitude q e A
          (Complex.log P) =
        q*A.re-(1/2)*Real.log q-
          (3/2)*Real.log e+
          (Complex.log P).re by
        unfold tempoLogAmplitude
        ring)

  rw [← Real.sqrt_eq_rpow] at hExact

  have hePow : e^(3/2:ℝ) ≤ e := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge
        he he1
        (by norm_num : (1:ℝ) ≤ 3/2)

  have hAmp :
      ‖Complex.exp ((q:ℂ)*A)‖ ≤
        Real.exp Hmax*Real.sqrt q*e/pmin := by

    rw [hExact]

    have H := Real.exp_le_exp.mpr hH

    calc
      _ ≤ Real.exp Hmax*Real.sqrt q*e/‖P‖ :=
        div_le_div_of_nonneg_right
          (mul_le_mul
            (mul_le_mul_of_nonneg_right H
              (Real.sqrt_nonneg q))
            hePow
            (by positivity)
            (by positivity))
          (norm_nonneg P)
      _ ≤ _ :=
        div_le_div_of_nonneg_left
          (by positivity) hpmin hP

  have hb : q*μ/2 ≤ bG.re := by
    unfold bG
    rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re,
      Complex.mul_re]
    simp only [Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ hq.le)
      (by norm_num)

  have hGauss :
      Real.sqrt (Real.pi/bG.re) ≤
        Real.sqrt (2*Real.pi/μ)/Real.sqrt q := by

    rw [← Real.sqrt_div
      (show 0 ≤ 2*Real.pi/μ by positivity)]

    apply Real.sqrt_le_sqrt

    calc
      _ ≤ Real.pi/(q*μ/2) :=
        div_le_div_of_nonneg_left
          Real.pi_pos.le (by positivity) hb
      _ = _ := by
        field_simp [hq.ne',hμ.ne'] <;> ring

  have hProd :
      ‖Complex.exp ((q:ℂ)*A)‖ *
        Real.sqrt (Real.pi/bG.re) ≤

      Real.exp Hmax*e/pmin *
        Real.sqrt (2*Real.pi/μ) := by

    calc
      _ ≤
        (Real.exp Hmax*Real.sqrt q*e/pmin) *
        (Real.sqrt (2*Real.pi/μ)/Real.sqrt q) :=
        mul_le_mul hAmp hGauss
          (Real.sqrt_nonneg _)
          (by positivity)
      _ = _ := by
        field_simp [
          (Real.sqrt_pos.2 hq).ne',
          hpmin.ne'] <;> ring

  have hE : Eamp ≤ K*σ*e := by

    calc
      Eamp =
        (‖c12Normalizer‖*(C*σ)) *
          (‖Complex.exp ((q:ℂ)*A)‖ *
            Real.sqrt (Real.pi/bG.re)) := by
        unfold Eamp
        ring
      _ ≤
        (‖c12Normalizer‖*(C*σ)) *
          (Real.exp Hmax*e/pmin *
            Real.sqrt (2*Real.pi/μ)) :=
        mul_le_mul_of_nonneg_left hProd
          (by
            have := c13_scale_pos hq
            positivity)
      _ = _ := by unfold K; ring

  calc
    _ ≤ (K*σ*e)/e^2/e₀^2 :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hE
          (sq_nonneg _))
        (sq_nonneg _)
    _ = K*σ/(e*e₀^2) := by
      field_simp [he.ne',he₀.ne'] <;> ring
    _ ≤ K*σ/((e₀/2)*e₀^2) :=
      div_le_div_of_nonneg_left
        (by
          have := c13_scale_pos hq
          unfold K
          positivity)
        (by positivity)
        (mul_le_mul_of_nonneg_right
          hhalf (sq_nonneg _))
    _ = _ := by
      field_simp [he₀.ne'] <;> ring

/-- The remaining scalar bound vanishes
on the genuine physical Lambert scale. -/
theorem eventually_d74_amplitude_scale_vanish
    (t₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :

    ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,

        c13Scale (q:ℝ) /
          (tempoPhysicalEps q hq t₀)^3 < η := by

  have hLog :
      Tendsto (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hDecay :
      Tendsto
        (fun q : ℕ =>
          Real.log (q:ℝ)^3/
            (q:ℝ)^(1/5:ℝ))
        atTop (𝓝 0) :=
    (tempoSaddle_log_window_vanish
      3 (alpha:=1/5) (by norm_num)).comp
        tendsto_natCast_atTop_atTop

  have h8 :
      Tendsto
        (fun q : ℕ =>
          8*(Real.log (q:ℝ)^3/
            (q:ℝ)^(1/5:ℝ)))
        atTop (𝓝 0) := by

    simpa only [mul_zero] using
      (tendsto_const_nhds
        (x:=(8:ℝ))).mul hDecay

  filter_upwards [
    hLog.eventually
      (eventually_ge_atTop
        (max 1 (tempoLambertOffset t₀))),
    (tendsto_order.1 h8).2 η hη]
    with q hLarge hSmall

  intro hq

  let W := tempoPhysicalW q hq t₀
  let L := Real.log (q:ℝ)

  have hw : 0 < W :=
    tempo_physicalW_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hEq := tempo_physicalW_log_eq q hq t₀

  change W+Real.log W =
    L+tempoLambertOffset t₀ at hEq

  have hL : 1 ≤ L :=
    (le_max_left _ _).trans hLarge

  have hOffset : tempoLambertOffset t₀ ≤ L :=
    (le_max_right _ _).trans hLarge

  have hWup : W ≤ 2*L := by
    by_cases h : 1 ≤ W
    · linarith only [
        hEq,hOffset,Real.log_nonneg h]
    · linarith only [hL,lt_of_not_ge h]

  have hp :
      0 < (q:ℝ)^(1/5:ℝ) :=
    Real.rpow_pos_of_pos hqR _

  change c13Scale (q:ℝ)/(1/W)^3 < η

  rw [c13Scale,Real.rpow_neg hqR.le]

  calc
    _ = W^3/(q:ℝ)^(1/5:ℝ) := by
      field_simp [hw.ne',hp.ne'] <;> ring
    _ ≤ (2*L)^3/(q:ℝ)^(1/5:ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hw.le hWup 3)
        hp.le
    _ = 8*(L^3/(q:ℝ)^(1/5:ℝ)) := by ring
    _ < η := hSmall

end
end Nuttall.DeficitII
