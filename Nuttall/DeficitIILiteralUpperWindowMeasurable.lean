import Nuttall.DeficitIIExteriorLiteralDerivative
import Nuttall.DeficitIICorrectionMomentAnalytic
import Nuttall.DeficitIIPhysicalActionStability
import Nuttall.DeficitIISameCutCentralMass
import Nuttall.DeficitIIReferenceToCentral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

set_option autoImplicit false

/-- Quantitative placement of the actual
    upper D33 window.

    The stationary root is supplied,
    not independently selected. -/
theorem a57_actual_upper_window_subset
    {e lam B : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (z : ℂ)
    (q : ℕ)

    (hq : 0 < q)
    (he : 0 < e)
    (heSmall : e ≤ 1/4)

    (hBLo : (4/3:ℝ) ≤ B)
    (hBHi : B ≤ 2)

    (hData : A52StationaryData S f z B)

    (hV :
      ‖tempoSaddleH S.a S.b S.u S.h S.R
        e (z^2)-1‖ ≤ 1/16)

    (hse : c13Scale (q:ℝ) ≤ e) :

    let w := c18W S.a S.b z

    S.b+c13Width (q:ℝ) < w.im ∧

    c14Window q w.im ⊆
      Ioc S.b (S.b+1) := by

  intro w

  have hB : 0 < B := by
    linarith only [hBLo]

  let V :=
    tempoSaddleH S.a S.b S.u S.h S.R
      e (z^2)

  have hstat :
      z*V = ((B*e:ℝ):ℂ) :=
    hData.equation

  have hz :
      ‖z‖ ≤ (16*B/7)*e := by

    have H := hData.size

    rw [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at H

    linarith only [H]

  have hNear :
      ‖z-((B*e:ℝ):ℂ)‖ ≤ B*e/7 := by

    calc
      _ = ‖z*(V-1)‖ := by

        rw [show
          z-((B*e:ℝ):ℂ) =
            -(z*(V-1)) by
              rw [← hstat]
              ring,
          norm_neg]

      _ = ‖z‖*‖V-1‖ := norm_mul _ _

      _ ≤ ((16*B/7)*e)*(1/16) :=
        mul_le_mul hz hV
          (norm_nonneg _) (by positivity)

      _ = _ := by ring

  have hRe :
      |z.re-B*e| ≤ B*e/7 := by

    simpa only [
      Complex.sub_re,Complex.ofReal_re]
      using
        (Complex.abs_re_le_norm
          (z-((B*e:ℝ):ℂ))).trans hNear

  have hIm :
      |z.im| ≤ B*e/7 := by

    simpa only [
      Complex.sub_im,Complex.ofReal_im,sub_zero]
      using
        (Complex.abs_im_le_norm
          (z-((B*e:ℝ):ℂ))).trans hNear

  have hReLo : (6/7)*(B*e) ≤ z.re := by
    linarith only [(abs_le.mp hRe).1]

  have hReHi : z.re ≤ (8/7)*(B*e) := by
    linarith only [(abs_le.mp hRe).2]

  have hRe2Lo :=
    pow_le_pow_left₀
      (show 0 ≤ (6/7:ℝ)*(B*e)
        by positivity) hReLo 2

  have hRe2Hi :=
    pow_le_pow_left₀
      (show 0 ≤ z.re by
        exact (by positivity :
          0 ≤ (6/7:ℝ)*(B*e)).trans hReLo)
      hReHi 2

  have hIm2 :=
    pow_le_pow_left₀
      (abs_nonneg z.im) hIm 2

  rw [sq_abs] at hIm2

  have hHeight :
      w.im-S.b = z.re^2-z.im^2 := by

    simp only [
      w,c18W,Complex.add_im,
      cartPoint_im,Complex.I_mul_im,
      pow_two,Complex.mul_re]

    ring

  have hHeightLo :
      (5/7)*(B*e)^2 ≤ w.im-S.b := by
    nlinarith only [
      hHeight,hRe2Lo,hIm2]

  have hHeightHi :
      w.im-S.b ≤ 2*(B*e)^2 := by
    nlinarith only [
      hHeight,hRe2Hi,
      sq_nonneg z.im,sq_nonneg (B*e)]

  have hWidth :
      c13Width (q:ℝ) ≤ e^2 := by

    unfold c13Width

    exact pow_le_pow_left₀
      (c13_scale_pos
        (by exact_mod_cast hq)).le
      hse 2

  have hB2Lo : (16/9:ℝ) ≤ B^2 := by

    have H :=
      pow_le_pow_left₀
        (by norm_num : (0:ℝ) ≤ 4/3)
        hBLo 2

    norm_num at H

    exact H

  have hHeightStrict :
      e^2 < w.im-S.b := by

    calc
      e^2 = 1*e^2 := by ring

      _ < ((5/7)*B^2)*e^2 :=
        mul_lt_mul_of_pos_right
          (by linarith only [hB2Lo])
          (pow_pos he 2)

      _ = (5/7)*(B*e)^2 := by ring

      _ ≤ _ := hHeightLo

  have hGap :
      S.b+c13Width (q:ℝ) < w.im := by
    linarith only [hWidth,hHeightStrict]

  have hB2Hi : B^2 ≤ 4 := by
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ hB.le hBHi 2

  have he2 : e^2 ≤ 1/16 := by
    norm_num at *
    nlinarith only [
      mul_nonneg he.le
        (sub_nonneg.mpr heSmall),
      heSmall]

  have hProd :=
    mul_le_mul_of_nonneg_right
      hB2Hi (sq_nonneg e)

  have hUpper :
      w.im+c13Width (q:ℝ) ≤ S.b+1 := by

    nlinarith only [
      hHeightHi,hWidth,hProd,he2]

  refine ⟨hGap,?_⟩

  intro y hy

  change y ∈ Icc
    (w.im-c13Width (q:ℝ))
    (w.im+c13Width (q:ℝ)) at hy

  exact ⟨by linarith only [hy.1,hGap],
    hy.2.trans hUpper⟩

/-- Actual literal density is measurable
    on the true upper stationary window.

    C22 supplies analytic phase.
    B9 supplies analytic raw weight.
    C14 supplies exact vertical transport.

    No global integrability is used. -/
theorem a57_literal_upper_window_measurable
    {e lam δ m X J d U B : ℝ}

    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (z : ℂ)
    (q : ℕ)

    (hCut : A44PhysicalCutData
      S f δ m X J d U)

    (hData : A52StationaryData S f z B)

    (hq : 0 < q)
    (he : 0 < e)
    (hm : 0 < m)
    (heSmall : e ≤ 1/4)

    (hBLo : (4/3:ℝ) ≤ B)
    (hBHi : B ≤ 2)

    (hV :
      ‖tempoSaddleH S.a S.b S.u S.h S.R
        e (z^2)-1‖ ≤ 1/16)

    (hse : c13Scale (q:ℝ) ≤ e)

    (hEndpoint :
      S.a+e^6 ≤ (c18W S.a S.b z).re)

    (hStrip :
      1 < 4*(q:ℝ)*e*(c18W S.a S.b z).re) :

    let w := c18W S.a S.b z

    c14Window q w.im ⊆ Ioc S.b (S.b+1) ∧

    ContinuousOn
      (a51CentralDensity S q f w)
      (Ioi S.b) ∧

    AEStronglyMeasurable
      (a51CentralDensity S q f w)
      (volume.restrict (c14Window q w.im)) := by

  intro w

  obtain ⟨_,hWindow⟩ :=
    a57_actual_upper_window_subset
      S f z q hq he heSmall
      hBLo hBHi hData hV hse

  let D := 4*(q:ℝ)*e

  let γ (y : ℝ) :=
    cartPoint w.re y

  let φ :=
    c18LiteralPhi
      S.a S.b S.u S.h S.R lam e f

  have hD : 0 < D := by
    unfold D
    positivity

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hγ : Continuous γ := by
    unfold γ cartPoint
    fun_prop

  -- A44 depth supplies the strict
  -- interior cut condition of C22.

  have hInterior :
      ∀ y ∈ Ioo (-S.b) S.b, S.a < f y := by

    intro y hy

    have hDepth :=
      (hCut.level_depth y
        (Ioo_subset_Icc_self hy)).2.2

    have hAbs : |y| < S.b :=
      abs_lt.mpr ⟨hy.1,hy.2⟩

    have hPos :=
      mul_pos hm (sub_pos.mpr hAbs)

    linarith only [hDepth,hPos]

  -- B9: literal first mode times the
  -- entire Dirichlet tail, at j = 0.

  have hRaw :
      ContinuousOn
        (fun y =>
          correctionMomentIntegrand
            q 0 D e (γ y))
        (Ioi S.b) := by

    apply (correctionMoment_analyticOnNhd
      hD q 0 e).continuousOn.comp'
        hγ.continuousOn

    intro y hy

    change 1 < D*(γ y).re

    simpa only [D,γ,cartPoint_re]
      using hStrip

  -- C22: exact calibrated phase.
  -- No local branch is chosen again.

  have hGauge :
      ContinuousOn
        (fun y =>
          Complex.exp ((q:ℂ)*
            (φ (γ y)+
              physicalMellinPotential e (γ y))))
        (Ioi S.b) := by

    intro y hy

    have hWing :
        γ y ∈ c22Wing S.b 1 := by

      simpa [c22Wing,γ,cartPoint_im]
        using (show S.b < y from hy)

    have hφ :
        AnalyticAt ℂ φ (γ y) :=
      c22_literal_analytic
        hu S.b_pos hCut.cont
        hCut.ends.1 hCut.ends.2
        hInterior hWing

    have him : (γ y).im ≠ 0 := by
      simp only [γ,cartPoint_im]
      exact (S.b_pos.trans hy).ne'

    have hlog :
        AnalyticAt ℂ Complex.log (γ y) :=
      analyticAt_id.clog
        (Complex.mem_slitPlane_iff.mpr
          (Or.inr him))

    have hPot :
        AnalyticAt ℂ
          (physicalMellinPotential e) (γ y) := by

      unfold physicalMellinPotential
      fun_prop

    have H :=
      (analyticAt_const.mul
        (hφ.add hPot)).cexp

    exact
      (H.continuousAt.comp
        hγ.continuousAt).continuousWithinAt

  -- Exact algebraic identity of weights.
  -- B9's potential cancels, leaving
  -- precisely the literal C13 weight.

  have hWeight :
      ContinuousOn
        (fun y => c13RHWeight q e φ (γ y))
        (Ioi S.b) := by

    apply (hRaw.mul hGauge).congr

    intro y hy

    unfold correctionMomentIntegrand
      firstModeWeight c13RHWeight

    simp only [pow_zero,one_mul]

    rw [show
      (q:ℂ)*φ (γ y) =
        -((q:ℂ)*
          physicalMellinPotential e (γ y))+
        (q:ℂ)*(φ (γ y)+
          physicalMellinPotential e (γ y))
        by ring,
      Complex.exp_add]

    simp only [Pi.mul_apply]
    dsimp only [D]
    rw [add_comm ((q:ℂ) * physicalMellinPotential e (γ y)) ((q:ℂ) * φ (γ y))]
    ring

  have hlo : f (-S.b)+e^6 ≤ w.re := by
    rw [hCut.ends.1]
    exact hEndpoint

  have hhi : f S.b+e^6 ≤ w.re := by
    rw [hCut.ends.2]
    exact hEndpoint

  -- On the upper wing the actual
  -- correction tangent equals I.

  have hCont :
      ContinuousOn
        (a51CentralDensity S q f w)
        (Ioi S.b) := by

    apply
      ((((continuousOn_const : ContinuousOn (fun _ : ℝ => I) (Ioi S.b))).mul hWeight).div_const
        tempoContourDen).congr

    intro y hy

    have hyAbs : S.b < |y| := by
      rw [abs_of_pos (S.b_pos.trans hy)]
      exact hy

    change
      (((deriv (correctionX S.b w.re e f) y : ℝ) : ℂ) + I) *
        tempoFredholmWeight q (4*(q:ℝ)*e) e
          (c18LiteralG S.a S.b S.u S.h S.R lam e f)
          (calibratedMellinLevel S.a S.u S.h S.R lam e)
          (correctionPoint S.b w.re e f y) / tempoContourDen =
        I * c13RHWeight q e φ (γ y) / tempoContourDen

    rw [c14_exterior_deriv_zero
          S.b_pos.le hlo hhi hyAbs,
        correctionPoint_eq_vertical_outside
          S.b_pos.le hlo hhi hyAbs,
        c14_weight_eq]

    simp only [Complex.ofReal_zero,zero_add]

    rfl

  refine ⟨hWindow,hCont,?_⟩

  exact
    (hCont.mono
      (fun y hy => (hWindow hy).1)).aestronglyMeasurable
        measurableSet_Icc

end
end Nuttall.DeficitII
