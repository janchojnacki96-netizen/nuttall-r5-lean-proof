import Nuttall.DeficitIICentralCombinedCaps
import Nuttall.DeficitIICorrectionLipschitzFTC
import Nuttall.DeficitIISaddleTransitionMass
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterWeight
open scoped ENNReal Topology

noncomputable section

/-- The actual contour tangent, not phaseM. -/
theorem c29_tangent_cap
    {b xstar e : ℝ}
    {χ : ℝ → ℝ} {J : NNReal}
    (hb : 0 ≤ b)
    (hLip : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ (J:ℝ)*|u-v|)
    (y : ℝ) :

    ‖((deriv (correctionX b xstar e χ) y
      : ℝ):ℂ)+I‖ ≤ (J:ℝ)+1 := by

  have hX :=
    correctionX_lipschitzWith
      (xstar := xstar) (ε := e)
      (L := J) hb hLip

  have hd :=
    norm_deriv_le_of_lipschitz
      (x₀ := y) hX

  calc
    _ ≤
      ‖((deriv (correctionX b xstar e χ) y
        : ℝ):ℂ)‖ + ‖I‖ :=
      norm_add_le _ _

    _ ≤ (J:ℝ)+1 := by
      rw [Complex.norm_real,Complex.norm_I]
      exact add_le_add_left hd 1

/-- Extend the zero-coordinate C13 density
identity to the actual nonvertical tangent. -/
theorem c29_density_norm
    (q : ℕ) (e b xstar y : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ) :

    let w := correctionPoint b xstar e χ y
    let τ :=
      ((deriv (correctionX b xstar e χ) y
        : ℝ):ℂ)+I
    let φ := c14Phase e G ell

    ‖c14GlobalDensity q e b xstar χ G ell y‖ =

      ‖τ‖ *
        (‖c12Normalizer‖ *
          ‖c13Amplitude q e w 0‖) *

      Real.exp ((q:ℝ)*(c13Action e φ w).re) := by

  intro w τ φ

  have hF :
      c13Density q e φ w 0 =
        (c12Normalizer *
          Complex.exp
            ((q:ℂ)*c13Action e φ w)) *
          c13Amplitude q e w 0 := by

    simpa [c13Remainder,c13Vertical,c12Gaussian]
      using c13_density_factor q e φ w 0 0

  have hTransport :
      c14GlobalDensity q e b xstar χ G ell y =
        (τ/I)*c13Density q e φ w 0 := by

    simp only [
      c14GlobalDensity,tempoContourDensity,
      c14_weight_eq,c13Density,c13Vertical,
      Complex.ofReal_zero,mul_zero,add_zero,
      w,τ,φ]

    simp only [div_eq_mul_inv]

    calc
      _ = _ * (I⁻¹*I) := by
        rw [inv_mul_cancel₀ Complex.I_ne_zero,mul_one]
      _ = _ := by ring

  rw [hTransport,hF]

  simp [norm_mul,norm_div,Complex.norm_exp,Complex.mul_re] <;> ring

/-- Actual amplitude cap, using C13b rather
than assuming a bounded literal amplitude. -/
theorem c29_amplitude_cap
    {q : ℕ} {e c xstar H : ℝ}
    {w : ℂ}

    (hq : 0 < q)
    (he : 0 < e)
    (hc : 0 < c)
    (hx : c*e^3 ≤ xstar)
    (hw : xstar ≤ w.re)
    (hW : ‖w‖ ≤ H)

    (hlarge :
      32 ≤ 4*(q:ℝ)*c*e^4) :

    ‖c13Amplitude q e w 0‖ ≤
      36*H^(7/4:ℝ) := by

  let d : ℝ := 4*(q:ℝ)*e

  have hd : 0 < d := by
    unfold d
    positivity

  have hw0 : 0 ≤ w.re :=
    (show 0 ≤ c*e^3 by positivity).trans
      (hx.trans hw)

  have hnorm :
      c*e^3 ≤ ‖w‖ :=
    hx.trans (hw.trans (Complex.re_le_norm _))

  have hdn : 32 ≤ d*‖w‖ := by
    calc
      _ ≤ 4*(q:ℝ)*c*e^4 := hlarge
      _ = d*(c*e^3) := by unfold d; ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hnorm hd.le

  have hdn0 : 0 < d*‖w‖ := by
    linarith only [hdn]

  have hRatio :
      129/(d*‖w‖) ≤ 5 :=
    (div_le_iff₀ hdn0).mpr
      (by linarith only [hdn])

  have hPower :
      ‖w^(7/4:ℂ)‖ ≤ H^(7/4:ℝ) := by

    rw [show (7/4:ℂ) = ((7/4:ℝ):ℂ)
      by norm_num,Complex.norm_cpow_real]

    exact Real.rpow_le_rpow
      (norm_nonneg _) hW (by norm_num)

  have hErr :=
    c13_first_prefactor_error hd hw0 hdn

  have hPref :
      ‖firstModePrefactor d w‖ ≤
        6*H^(7/4:ℝ) := by

    calc
      _ =
        ‖(firstModePrefactor d w -
          w^(7/4:ℂ))+w^(7/4:ℂ)‖ := by
        rw [sub_add_cancel]

      _ ≤ _ := norm_add_le _ _

      _ ≤
        ‖w^(7/4:ℂ)‖*(129/(d*‖w‖)) +
          ‖w^(7/4:ℂ)‖ :=
        add_le_add_left hErr _

      _ ≤
        ‖w^(7/4:ℂ)‖*5 +
          ‖w^(7/4:ℂ)‖ :=
        add_le_add_left
          (mul_le_mul_of_nonneg_left
            hRatio (norm_nonneg (w^(7/4:ℂ)))) _

      _ = 6*‖w^(7/4:ℂ)‖ := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hPower (by norm_num)

  have hTail :=
    c13_relative_tail_bound
      (q := q) he.le hx hw
      (by linarith only [hlarge])

  have hLog :
      0 ≤ Real.log (3/2) :=
    Real.log_nonneg (by norm_num)

  have hExp :
      Real.exp
        (-2*c*Real.log (3/2)*(q:ℝ)*e^4)
        ≤ 1 := by

    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr

    have H₀ :
        0 ≤ 2*c*Real.log (3/2)*(q:ℝ)*e^4 :=
      by positivity

    linarith only [H₀]

  have hTail6 :
      ‖1+c13RelativeTail d w‖ ≤ 6 := by

    have h5 : ‖c13RelativeTail d w‖ ≤ 5 := by
      calc
        _ ≤ _ := hTail
        _ ≤ 5*1 :=
          mul_le_mul_of_nonneg_left
            hExp (by norm_num)
        _ = _ := by ring

    calc
      _ ≤ ‖(1:ℂ)‖+‖c13RelativeTail d w‖ :=
        norm_add_le _ _
      _ ≤ 6 := by rw [norm_one]; linarith

  have hAmp :
      ‖firstModePrefactor d w *
        (1+c13RelativeTail d w)‖ ≤
          36*H^(7/4:ℝ) := by

    rw [norm_mul]

    calc
      _ ≤ (6*H^(7/4:ℝ))*6 :=
        mul_le_mul hPref hTail6
          (norm_nonneg _) (mul_nonneg (by norm_num) (Real.rpow_nonneg ((norm_nonneg w).trans hW) _))
      _ = _ := by ring

  simpa only [
    c13Amplitude,c13Vertical,
    Complex.ofReal_zero,mul_zero,add_zero,d]
    using hAmp

/-- Literal absolute central mass.

The phase input is exactly C26c/C28.
The endpoint-distance input is the closed
segment receipt from c26_combined_caps.

No assumptions on either infinite wing.
No global integrability hypothesis. -/
theorem c29_central_literal_mass
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (xstar ystar c k L : ℝ)
    (J : NNReal)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hk : 0 < k)
    (hL : 0 ≤ L)

    (hbudget : 384*|S.a| ≤ e)
    (hxstar : c*e^3 ≤ xstar)

    (hlarge :
      32 ≤ 4*(q:ℝ)*c*e^4)

    (hLip : ∀ y ∈ Icc (-S.b) S.b,
      ∀ z ∈ Icc (-S.b) S.b,
        |χ y-χ z| ≤ (J:ℝ)*|y-z|)

    (hEndCap : ∀ y ∈ Icc (-S.b) S.b,
      ‖correctionPoint S.b xstar e χ y -
        cartPoint S.a S.b‖ ≤ L)

    (hphase : ∀ y ∈ Icc (-S.b) S.b,

      (c13Action e
        (c18LiteralPhi
          S.a S.b S.u S.h S.R lam e χ)
        (correctionPoint S.b xstar e χ y)).re
          ≤ -k*e^4) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    let U := Icc (-S.b) S.b

    let Sstar :=
      c13Action e φ (cartPoint xstar ystar)

    let C₀ :=
      ((J:ℝ)+1) *
        (‖c12Normalizer‖ *
          (36*(L+4)^(7/4:ℝ)))

    AEStronglyMeasurable ν
      (volume.restrict U) →

    IntegrableOn ν U volume ∧

    c8AbsMass volume ν U ≤
      (2*S.b)*C₀ *
        Real.exp (-k*(q:ℝ)*e^4) ∧

    c8AbsMass volume ν U /
      Real.exp ((q:ℝ)*Sstar.re) ≤

      (2*S.b)*C₀ *
        Real.exp
          (-k*(q:ℝ)*e^4 -
            (q:ℝ)*Sstar.re) := by

  intro φ ν U Sstar C₀ hMeas

  obtain ⟨ha,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hA :
      ‖cartPoint S.a S.b‖ ≤ 4 := by

    have H :=
      c23_cart_distance 0 S.a S.b 0

    have hzero : cartPoint 0 0 = 0 := by
      simp [cartPoint]

    simp only [
      hzero,sub_zero,
      abs_of_nonneg S.b_pos.le] at H

    linarith only [H,ha,hb3]

  have hC₀ : 0 ≤ C₀ := by
    unfold C₀
    positivity

  let A₀ := C₀*Real.exp (-k*(q:ℝ)*e^4)

  have hpoint :
      ∀ y ∈ U, ‖ν y‖ ≤ A₀ := by

    intro y hy

    let w := correctionPoint S.b xstar e χ y

    have hW : ‖w‖ ≤ L+4 := by
      calc
        _ =
          ‖(w-cartPoint S.a S.b)+
            cartPoint S.a S.b‖ := by
          rw [sub_add_cancel]

        _ ≤ _ := norm_add_le _ _

        _ ≤ _ :=
          add_le_add (hEndCap y hy) hA

    have hAmp :=
      c29_amplitude_cap
        hq he hc hxstar
        (correctionPoint_re_lower
          S.b xstar e χ y)
        hW hlarge

    have hτ :=
      c29_tangent_cap
        (xstar := xstar) (e := e)
        S.b_pos.le hLip y

    have hexp :
        Real.exp ((q:ℝ)*
          (c13Action e φ w).re) ≤
          Real.exp (-k*(q:ℝ)*e^4) := by

      apply Real.exp_le_exp.mpr

      calc
        _ ≤ (q:ℝ)*(-k*e^4) :=
          mul_le_mul_of_nonneg_left
            (hphase y hy) (by positivity)
        _ = _ := by ring

    unfold ν

    rw [c29_density_norm]

    apply mul_le_mul _ hexp
      (Real.exp_pos _).le hC₀

    unfold C₀

    exact mul_le_mul hτ
      (mul_le_mul_of_nonneg_left
        hAmp (norm_nonneg _))
      (by positivity) (by positivity)

  -- Integrate the constant majorant on
  -- the finite central parameter interval.
  have hU : MeasurableSet U :=
    measurableSet_Icc

  have hfin : (volume : Measure ℝ) U ≠ ∞ := by
    change volume (Icc (-S.b) S.b) ≠ ∞
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

  have hConst :
      Integrable (fun _ : ℝ => A₀)
        (volume.restrict U) :=
    integrableOn_const hfin

  have hAE :
      ∀ᵐ y ∂volume.restrict U,
        ‖ν y‖ ≤ A₀ :=
    (ae_restrict_iff' hU).2
      (Eventually.of_forall hpoint)

  have hI :
      Integrable ν (volume.restrict U) :=
    hConst.mono' hMeas hAE

  have hMass :
      c8AbsMass volume ν U ≤
        (2*S.b)*C₀ *
          Real.exp (-k*(q:ℝ)*e^4) := by

    unfold c8AbsMass

    calc
      _ ≤ ∫ y in U, A₀ :=
        integral_mono_ae hI.norm hConst hAE

      _ = _ := by

        rw [setIntegral_const,smul_eq_mul]

        change
          (volume : Measure ℝ).real
            (Icc (-S.b) S.b)*A₀ = _

        rw [Real.volume_real_Icc_of_le
          (by linarith [S.b_pos])]

        unfold A₀
        ring

  refine ⟨hI,hMass,?_⟩

  -- Preserve the absolute saddle normalization.
  calc
    _ ≤
      ((2*S.b)*C₀ *
        Real.exp (-k*(q:ℝ)*e^4)) /
          Real.exp ((q:ℝ)*Sstar.re) :=
      div_le_div_of_nonneg_right hMass
        (Real.exp_pos _).le

    _ = _ := by
      rw [mul_div_assoc,← Real.exp_sub]

end
end Nuttall.DeficitII
