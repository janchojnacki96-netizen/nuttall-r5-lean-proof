import Nuttall.DeficitIICentralLiteralMass
import Nuttall.DeficitIILiteralMassBudget
import Nuttall.DeficitIIExteriorLiteralDerivative
import Nuttall.DeficitIIExteriorMultiplierCap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.OuterWeight

noncomputable section

/-- Literal amplitude bounded AWAY from zero.
Uses the actual first-mode prefactor and
the complete relative Dirichlet tail. -/
theorem c45_literal_amplitude_lower
    {q : ℕ} {e c xstar : ℝ} {w : ℂ}

    (hq : 0 < q)
    (he : 0 < e)
    (hc : 0 < c)
    (hx : c*e^3 ≤ xstar)
    (hw : xstar ≤ w.re)
    (hw1 : 1 ≤ ‖w‖)

    (hlarge :
      258 ≤ 4*(q:ℝ)*c*e^4)

    (hsmallTail :
      5*Real.exp
        (-2*c*Real.log (3/2)*(q:ℝ)*e^4)
          ≤ 1/2) :

    (1/4:ℝ) ≤ ‖c13Amplitude q e w 0‖ := by

  let d : ℝ := 4*(q:ℝ)*e
  let P := w^(7/4:ℂ)
  let F := firstModePrefactor d w
  let J := c13RelativeTail d w

  have hd : 0 < d := by
    unfold d
    positivity

  have hw0 : 0 ≤ w.re :=
    (show 0 ≤ c*e^3 by positivity).trans
      (hx.trans hw)

  have hdn : 258 ≤ d*‖w‖ := by
    calc
      _ ≤ 4*(q:ℝ)*c*e^4 := hlarge
      _ = d*(c*e^3) := by unfold d; ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (hx.trans
            (hw.trans (Complex.re_le_norm w)))
          hd.le

  have hdn0 : 0 < d*‖w‖ := by
    linarith only [hdn]

  have hRatio :
      129/(d*‖w‖) ≤ 1/2 :=
    (div_le_iff₀ hdn0).mpr
      (by linarith only [hdn])

  have hP : 1 ≤ ‖P‖ := by

    unfold P

    rw [show (7/4:ℂ) =
      ((7/4:ℝ):ℂ) by norm_num,
      Complex.norm_cpow_real]

    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow
        (show (0:ℝ) ≤ 1 by norm_num)
        hw1 (by norm_num : (0:ℝ) ≤ 7/4)

  have hErr :=
    c13_first_prefactor_error
      hd hw0 (by linarith only [hdn])

  have hErrHalf :
      ‖F-P‖ ≤ ‖P‖*(1/2) :=
    hErr.trans
      (mul_le_mul_of_nonneg_left
        hRatio (norm_nonneg P))

  have hTri := norm_sub_le F (F-P)

  rw [show F-(F-P)=P by ring] at hTri

  have hF : (1/2:ℝ) ≤ ‖F‖ := by
    linarith only [hP,hErrHalf,hTri]

  have hTail :
      ‖J‖ ≤ 1/2 :=
    (c13_relative_tail_bound
      (q := q) he.le hx hw
      (by linarith only [hlarge])
      ).trans hsmallTail

  have hJtri :=
    norm_sub_le ((1:ℂ)+J) J

  rw [add_sub_cancel_right,norm_one]
    at hJtri

  have hJ : (1/2:ℝ) ≤ ‖1+J‖ := by
    linarith only [hTail,hJtri]

  have H : (1/4:ℝ) ≤ ‖F*(1+J)‖ := by

    rw [norm_mul]

    calc
      _ = (1/2:ℝ)*(1/2) := by norm_num
      _ ≤ _ :=
        mul_le_mul hF hJ
          (by norm_num) (norm_nonneg F)

  simpa only [
    c13Amplitude,c13Vertical,
    Complex.ofReal_zero,mul_zero,
    add_zero,F,J,d] using H

/-- The smaller interval of radius 1/q
lies inside the actual C12 window. -/
theorem c45_small_window_width
    {q : ℕ}
    (hq : 0 < q) :

    1/(q:ℝ) ≤ c13Width (q:ℝ) := by

  let s := c13Scale (q:ℝ)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hs1 : s ≤ 1 :=
    c15_scale_le_one hq

  have hInv : 1/(q:ℝ) = s^5 := by

    apply (div_eq_iff hqR.ne').mpr

    calc
      1 = (q:ℝ)*s^5 :=
        (c13_scale_identity hqR).symm
      _ = s^5*(q:ℝ) := by ring

  have hs3 : s^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ hs.le hs1 3

  rw [hInv]

  change s^5 ≤ s^2

  calc
    _ = s^2*s^3 := by ring
    _ ≤ s^2*1 :=
      mul_le_mul_of_nonneg_left
        hs3 (sq_nonneg s)
    _ = _ := mul_one _

/-- A coarse but uniform first-derivative
envelope on the actual upper vertical.

Unlike C33, no assumption shift ≤ t is
needed. We only need a bounded vertical
band for the narrow lower-mass argument. -/
theorem c45_upper_vertical_rate_cap
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar D y : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hD : 0 ≤ D)

    (hx : 0 ≤ xstar)
    (hgap : S.a+e^6 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)

    (hy : y ∈ Ioc S.b (S.b+1)) :

    let w := cartPoint xstar y

    ‖curvedRoot S.a S.b χ w *
      phaseM S.u S.h S.R e w‖ ≤
        10*(D+8) := by

  intro w

  obtain ⟨_,_,_,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hright : S.a < xstar := by
    linarith only [hgap,pow_pos he 6]

  have he3 : e^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 3

  have hΔ : xstar-S.a ≤ D :=
    hmove.trans
      (mul_le_of_le_one_right hD he3)

  have hA : w ≠ cartPoint S.a S.b := by
    intro E
    have H := congrArg Complex.re E
    simp [w] at H
    linarith only [hright,H]

  have hB : w ≠ cartPoint S.a (-S.b) := by
    intro E
    have H := congrArg Complex.re E
    simp [w] at H
    linarith only [hright,H]

  have hPlus :=
    c23_cart_distance
      S.a xstar y S.b

  have hMinus :=
    c23_cart_distance
      S.a xstar y (-S.b)

  rw [abs_of_nonneg
    (sub_nonneg.mpr hright.le),
    abs_of_nonneg
      (sub_nonneg.mpr hy.1.le)] at hPlus

  rw [abs_of_nonneg
    (sub_nonneg.mpr hright.le),
    abs_of_nonneg
      (by linarith [hy.1,S.b_pos])] at hMinus

  have hP :
      ‖w-cartPoint S.a S.b‖ ≤ D+8 := by
    change ‖cartPoint xstar y-
      cartPoint S.a S.b‖ ≤ _
    linarith only [hPlus,hΔ,hy.2]

  have hM :
      ‖w-cartPoint S.a (-S.b)‖ ≤ D+8 := by
    change ‖cartPoint xstar y-
      cartPoint S.a (-S.b)‖ ≤ _
    linarith only [hMinus,hΔ,hy.2,hb3]

  have hL : 0 ≤ D+8 := by linarith

  have hRoot :
      ‖curvedRoot S.a S.b χ w‖ ≤ D+8 := by

    apply (sq_le_sq₀
      (norm_nonneg _) hL).mp

    rw [curvedRoot_norm_sq hA hB,pow_two]

    exact mul_le_mul hP hM
      (norm_nonneg _) hL

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hRate :=
    c32_exterior_multiplier_cap (w := w)
      S.u_lower S.h_pos.le hR he.le
      (by
        simp only [w, cartPoint_re]
        linarith only [hx])
      (by
        simp only [w, cartPoint_im]
        exact hb1.trans
          (hy.1.le.trans (le_abs_self y)))

  have h2 : 2/S.R ≤ 2 :=
    (div_le_iff₀ hR).mpr
      (by linarith only [S.R_box.1])

  have hMult :
      ‖phaseM S.u S.h S.R e w‖ ≤ 10 := by
    linarith only [hRate,h2,he1]

  rw [norm_mul]

  exact (mul_le_mul hRoot hMult
    (norm_nonneg _) hL).trans_eq (by ring)

/-- Absolute lower mass on the TRUE upper
window. The narrower interval is used only
inside the proof; the conclusion concerns
the entire original C12 window. -/
theorem c45_upper_absolute_lower
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (xstar ystar c D : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hbudget : 384*|S.a| ≤ e)

    (hxstar : c*e^3 ≤ xstar)
    (hgap : S.a+e^6 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)

    (hends :
      χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hroom :
      c14Window q ystar ⊆
        Ioc S.b (S.b+1))

    (hlarge :
      258 ≤ 4*(q:ℝ)*c*e^4)

    (hsmallTail :
      5*Real.exp
        (-2*c*Real.log (3/2)*(q:ℝ)*e^4)
          ≤ 1/2) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    let W := c14Window q ystar

    let Nstar :=
      Real.exp ((q:ℝ)*
        (c13Action e φ
          (cartPoint xstar ystar)).re)

    -- Exact C22 receipt.
    (∀ y ∈ W,
      HasDerivAt φ
        (curvedRoot S.a S.b χ
          (cartPoint xstar y) *
          phaseM S.u S.h S.R e
            (cartPoint xstar y))
        (cartPoint xstar y)) →

    IntegrableOn ν W volume →

    (‖c12Normalizer‖/2) *
      Real.exp (-10*(D+8)) *
      (Nstar/(q:ℝ)) ≤

      c8AbsMass volume ν W := by

  intro φ ν W Nstar hRate hI

  let C := 10*(D+8)

  let w (y : ℝ) :=
    cartPoint xstar y

  let f (y : ℝ) :=
    (c13Action e φ (w y)).re

  let g (y : ℝ) :=
    ((curvedRoot S.a S.b χ (w y) *
      phaseM S.u S.h S.R e (w y))*I).re

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hω : 0 ≤ c13Width (q:ℝ) :=
    sq_nonneg _

  have hStar : ystar ∈ W := by
    change
      ystar-c13Width (q:ℝ) ≤ ystar ∧
        ystar ≤ ystar+c13Width (q:ℝ)
    constructor <;> linarith

  have hxs : 0 ≤ xstar :=
    (show 0 ≤ c*e^3 by positivity).trans
      hxstar

  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hends.1]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hends.2]

  have hf (y : ℝ) (hy : y ∈ W) :
      HasDerivAt f (g y) y := by

    have H :=
      (hRate y hy).comp y
        (vertical_hasDerivAt xstar y)

    have H' :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt
        y H

    have H'' :=
      H'.sub_const
        ((2*Real.log 2*e)*xstar)

    simpa only [
      f,g,w,c13Action,
      Function.comp_def,
      Complex.reCLM_apply,Complex.sub_re,
      Complex.re_ofReal_mul,cartPoint_re]
      using H''

  have hSlope (y : ℝ) (hy : y ∈ W) :
      ‖g y‖ ≤ C := by

    have H :=
      c45_upper_vertical_rate_cap
        S χ xstar D y
        he he1 hbudget hD
        hxs hgap hmove (hroom hy)

    unfold g

    refine (Complex.abs_re_le_norm _).trans ?_

    change ‖(curvedRoot S.a S.b χ (w y) *
      phaseM S.u S.h S.R e (w y))*I‖ ≤ C

    rw [norm_mul,Complex.norm_I,mul_one]

    exact H

  have hConv : Convex ℝ W :=
    convex_Icc _ _

  -- Uniform first-order control on the
  -- actual C12 window, with the same center.
  have hLip (y : ℝ) (hy : y ∈ W) :
      |f y-f ystar| ≤ C*|y-ystar| := by

    have H :=
      hConv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => (hf v hv).hasDerivWithinAt)
        hSlope hStar hy

    simpa only [Real.norm_eq_abs] using H

  let U :=
    Icc (ystar-1/(q:ℝ))
      (ystar+1/(q:ℝ))

  have hsub : U ⊆ W := by

    intro y hy

    have H := c45_small_window_width hq

    change
      ystar-c13Width (q:ℝ) ≤ y ∧
        y ≤ ystar+c13Width (q:ℝ)

    exact ⟨by linarith only [hy.1,H],
      by linarith only [hy.2,H]⟩

  let A₀ :=
    (‖c12Normalizer‖/4) *
      Nstar*Real.exp (-C)

  have hA₀ : 0 ≤ A₀ := by
    unfold A₀ Nstar
    positivity

  have hpoint : ∀ y ∈ U, A₀ ≤ ‖ν y‖ := by

    intro y hy

    have hyW := hsub hy
    have hyB := hroom hyW

    have hdist : |y-ystar| ≤ 1/(q:ℝ) := by
      apply abs_le.mpr
      exact ⟨by linarith [hy.1],
        by linarith [hy.2]⟩

    have hC : 0 ≤ C := by
      unfold C
      positivity

    have hDiff :=
      (hLip y hyW).trans
        (mul_le_mul_of_nonneg_left
          hdist hC)

    have hLow :
        f ystar-C*(1/(q:ℝ)) ≤ f y := by
      linarith only [
        (abs_le.mp hDiff).1]

    have hScaled :=
      mul_le_mul_of_nonneg_left hLow hqR.le

    have hCancel :
        (q:ℝ)*(f ystar-C*(1/(q:ℝ))) =
          (q:ℝ)*f ystar-C := by
      field_simp [hqR.ne'] <;> ring

    rw [hCancel] at hScaled

    have hExp :
        Nstar*Real.exp (-C) ≤
          Real.exp ((q:ℝ)*f y) := by

      unfold Nstar

      change
        Real.exp ((q:ℝ)*f ystar) *
          Real.exp (-C) ≤ _

      rw [← Real.exp_add]

      apply Real.exp_le_exp.mpr
      linarith only [hScaled]

    obtain ⟨_,_,_,hb1,_,_⟩ :=
      a19_saddle_box S he1 hbudget

    have hw1 : 1 ≤ ‖w y‖ := by

      calc
        _ ≤ y := hb1.trans hyB.1.le
        _ ≤ |y| := le_abs_self _
        _ = |(w y).im| := by simp [w]
        _ ≤ _ := Complex.abs_im_le_norm _

    have hAmp :=
      c45_literal_amplitude_lower
        hq he hc hxstar
        (show xstar ≤ (w y).re by simp [w])
        hw1 hlarge hsmallTail

    have hNorm :
        ‖ν y‖ =
          (‖c12Normalizer‖ *
            ‖c13Amplitude q e (w y) 0‖) *
          Real.exp ((q:ℝ)*f y) :=
      c19_density_vertical_norm
        q e S.b xstar y χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)
        S.b_pos.le hlo hhi hyB.1

    rw [hNorm]

    calc
      A₀ =
        (‖c12Normalizer‖*(1/4)) *
          (Nstar*Real.exp (-C)) := by
        unfold A₀
        ring

      _ ≤ _ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left
            hAmp (norm_nonneg _))
          hExp
          (by unfold Nstar; positivity)
          (by positivity)

  -- Integrate the norm, not the complex
  -- density, on the smaller interval.
  have hIU : IntegrableOn ν U volume :=
    hI.mono_set hsub

  have hLower :=
    setIntegral_mono_of_nonneg
      (f := fun _ : ℝ => A₀)
      (g := fun y => ‖ν y‖)
      (s := U)
      (fun _ _ => hA₀)
      hpoint hIU.norm

  rw [setIntegral_const,smul_eq_mul] at hLower

  have hlen :
      (volume : Measure ℝ).real U =
        2/(q:ℝ) := by

    unfold U

    rw [Real.volume_real_Icc_of_le
      (by linarith [one_div_pos.mpr hqR])]

    ring

  rw [hlen] at hLower

  have hMassMono :
      c8AbsMass volume ν U ≤
        c8AbsMass volume ν W := by

    unfold c8AbsMass

    exact integral_mono_measure
      (Measure.restrict_mono hsub le_rfl)
      (Eventually.of_forall
        (fun y => norm_nonneg (ν y)))
      hI.norm

  calc
    _ = (2/(q:ℝ))*A₀ := by
      unfold A₀ C
      ring

    _ ≤ c8AbsMass volume ν U :=
      hLower

    _ ≤ _ := hMassMono

end
end Nuttall.DeficitII
