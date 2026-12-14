import Nuttall.DeficitIIFirstModeUpperParallelTestBudget
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitICauchyActualStoppedWGeometryOfSameNativeBudgets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensEndpointAngles

open scoped ComplexConjugate

noncomputable section

set_option maxHeartbeats 1000000

/-- The actual inverse chart sends a narrow
    physical upward cone into the right
    model half-plane.

    Only the original Chart fields are used:
    centerVertical, relativeFirst and inverse. -/
theorem c79_upper_chart_positive_real
    {Q : Scales} {A w : ℂ}
    {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (C : Chart Q A F F₁ F₂ Z Z₁ 1)

    (hw : w ∈ closedBall A Q.R)
    (hp : F w ∈ closedBall (0:ℂ) Q.S)

    (hx : 0 ≤ (w-A).re)
    (hy : 0 < (w-A).im)

    (hCone : (w-A).re ≤ (w-A).im/8) :

    0 < (F w).re := by

  let p := F w
  let u := Z₁ 0
  let v := w-A

  have hS : 0 < Q.S :=
    Q.t₀_pos.trans
      (Q.t₀_lt_t₁.trans Q.t₁_lt_S)

  have hu : 0 < ‖u‖ := by

    have H := C.verticalTarget

    change Q.my ≤ 3*‖u‖/8 at H

    linarith only [H,Q.my_pos]

  have hZp : Z p = w :=
    C.left w hw hp

  -- Quantitative linearization of the
  -- actual inverse, on its original disk.
  let g (t : ℂ) := Z t-A-u*t

  have hDer (t : ℂ)
      (ht : t ∈ closedBall (0:ℂ) Q.S) :

      HasDerivWithinAt g (Z₁ t-u)
        (closedBall (0:ℂ) Q.S) t := by

    have hMul :
        HasDerivAt (fun s : ℂ => u*s) u t := by

      simpa only [mul_one] using
        (hasDerivAt_id' t).const_mul u

    exact
      (((C.inverse t ht).1.sub_const A
        ).sub hMul).hasDerivWithinAt

  have hLin :
      ‖v-u*p‖ ≤ (‖u‖/8)*‖p‖ := by

    have H :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le

        hDer

        (fun t ht => C.relativeFirst t ht)

        (convex_closedBall (0:ℂ) Q.S)

        (mem_closedBall_self hS.le)

        hp

    change ‖(Z p-A-u*p)-(Z 0-A-u*0)‖ ≤ (‖u‖/8)*‖p-0‖ at H
    rw [hZp,C.zero,mul_zero,sub_self,sub_zero,sub_zero] at H
    simpa only [v,sub_zero] using H

  have hLen :
      (7/8:ℝ)*‖u‖*‖p‖ ≤ ‖v‖ := by

    have H := norm_sub_norm_le (u*p) v

    rw [norm_mul,norm_sub_rev (u*p) v] at H

    nlinarith only [H,hLin]

  have hv : ‖v‖ ≤ v.re+v.im := by

    have hvRe : 0 ≤ v.re := hx
    have hvIm : 0 < v.im := hy
    simpa only [abs_of_nonneg hvRe,abs_of_pos hvIm]
      using Complex.norm_le_abs_re_add_abs_im v

  have hSize :
      ‖u‖*‖p‖ ≤ 9*v.im/7 := by

    nlinarith only [hLen,hv,hCone]

  -- Positive projection onto the actual
  -- center derivative, not a rotated
  -- or independently selected chart.
  have huRe : -‖u‖ ≤ u.re :=
    (abs_le.mp (Complex.abs_re_le_norm u)).1

  have huIm : ‖u‖/2 ≤ u.im := by

    simpa only [u,one_mul] using
      C.centerVertical

  have hProjection :
      ‖u‖*(3*v.im/8) ≤ (conj u*v).re := by

    rw [Complex.mul_re,
      Complex.conj_re,Complex.conj_im]

    have H₁ :=
      mul_le_mul_of_nonneg_right huRe hx

    have H₂ :=
      mul_le_mul_of_nonneg_right huIm hy.le

    have H₃ :=
      mul_le_mul_of_nonneg_left hCone hu.le

    nlinarith only [H₁,H₂,H₃]

  have hError :
      (conj u*(v-u*p)).re ≤
        ‖u‖*(9*v.im/56) := by

    calc
      _ ≤ ‖conj u*(v-u*p)‖ :=
        Complex.re_le_norm _

      _ = ‖u‖*‖v-u*p‖ := by
        rw [norm_mul,Complex.norm_conj]

      _ ≤ ‖u‖*((‖u‖/8)*‖p‖) :=
        mul_le_mul_of_nonneg_left hLin hu.le

      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hu.le
        nlinarith only [hSize]

  have hProd :
      (conj u*(u*p)).re =
        ‖u‖^2*p.re := by

    have H :
        conj u*u = ((‖u‖^2:ℝ):ℂ) := by

      simpa only [Complex.ofReal_pow] using
        Complex.conj_mul' u

    rw [← mul_assoc,H,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]

  have hSplit :=
    congrArg Complex.re
      (show conj u*v =
          conj u*(v-u*p)+conj u*(u*p) by ring)

  rw [Complex.add_re,hProd] at hSplit

  change 0 < p.re

  by_contra! hBad

  have H :=
    mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg ‖u‖) hBad

  nlinarith only [
    hProjection,hError,hSplit,H,
    mul_pos hu hy]

/-- C79: the original stopped selector is
    exactly none at the actual upper saddle.

    If the endpoint chart is inactive,
    the selector already returns none.

    If it is active, prove that its actual
    chart value is outside both lens sectors. -/
theorem c79_native_upper_saddle_label_none
    (stop : D10ActualStoppedContour)
    {e lam B : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (χ : ℝ → ℝ)
    {Fc₁ Fc₂ : ℂ → ℂ}

    -- Literal retained chart of the same frame.
    (C : Chart stop.Q
      (stop.E true).chart.tip
      (stop.F true) Fc₁ Fc₂
      (stop.E true).chart.Z
      (stop.E true).chart.W 1)

    (he : 0 < e)
    (heSmall : e ≤ 1/48)
    (hB : 0 < B)

    (hTip :
      (stop.E true).chart.tip =
        cartPoint S.a S.b)

    -- Original Part I seam receipts.
    (hUpper :
      ((stop.E true).chart.Z
        (-(stop.Q.t₀:ℂ))).im ≤ S.b)

    (hOrder :
      d8ActualStoppedLensSeam stop.E stop.Q false ≤
      d8ActualStoppedLensSeam stop.E stop.Q true)

    (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)

    -- D32, at the same actual root.
    (hRight : S.a < (c18W S.a S.b z).re)

    -- A49, upper horizontal displacement.
    (hShift :
      (c18W S.a S.b z).re-S.a ≤
        3*B^2*e^3)

    -- C65, lower vertical displacement.
    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    -- Existing C65 radius comparison.
    (hScale :
      2*stop.Q.V*stop.Q.C₁*e^6 ≤ B^2/4) :

    d8ActualStoppedOuterLensLabel
      stop.E stop.Q (e^8) stop.F χ
      (c18W S.a S.b z) = none := by

  classical

  let w := c18W S.a S.b z
  let A := (stop.E true).chart.tip

  have hS : 0 < stop.Q.S :=
    stop.Q.t₀_pos.trans
      (stop.Q.t₀_lt_t₁.trans stop.Q.t₁_lt_S)

  have hω : 0 < d8AxisFixedWidth stop.Q :=
    (d8AxisFixedWidth_admissible stop.Q).1

  have hTop : S.b < w.im := by

    have H : 0 < (B^2/2)*e^2 := by positivity

    linarith only [hVertical,H]

  -- Exact upper seam, in original height.
  have hSeam :
      d8ActualStoppedLensSeam stop.E stop.Q true
        ≤ S.b := by

    unfold d8ActualStoppedLensSeam

    simp only [if_true,
      d8ConjChart_negativeAxis,Complex.conj_im,
      neg_neg]

    linarith only [hUpper,hω]

  have hAbove :
      d8ActualStoppedLensSeam stop.E stop.Q true
        < w.im :=
    hSeam.trans_lt hTop

  have hNotLower :
      ¬ w.im <
        d8ActualStoppedLensSeam stop.E stop.Q false :=

    not_lt_of_ge
      (hOrder.trans hAbove.le)

  change d8ActualStoppedOuterLensLabel
    stop.E stop.Q (e^8) stop.F χ w = none

  by_cases hChart :
      d8ActualStoppedEndpointChartRegion
        stop.E stop.Q stop.F true w

  · -- Active chart: preserve the exact
    -- forward coordinate used by the selector.
    let p := stop.F true w

    have hw : w ∈ closedBall A stop.Q.R := by

      rw [mem_closedBall,dist_eq_norm]

      exact hChart.1.le

    have hp : p ∈ closedBall (0:ℂ) stop.Q.S := by

      rw [mem_closedBall,dist_zero_right]

      exact hChart.2.le

    have hx : 0 ≤ (w-A).re := by

      rw [Complex.sub_re,
        show A = cartPoint S.a S.b from hTip,
        cartPoint_re]

      exact sub_nonneg.mpr hRight.le

    have hy : 0 < (w-A).im := by

      rw [Complex.sub_im,
        show A = cartPoint S.a S.b from hTip,
        cartPoint_im]

      exact sub_pos.mpr hTop

    have hCone :
        (w-A).re ≤ (w-A).im/8 := by

      rw [Complex.sub_re,Complex.sub_im,
        show A = cartPoint S.a S.b from hTip,
        cartPoint_re,cartPoint_im]

      calc
        _ ≤ 3*B^2*e^3 := hShift

        _ = (3*e)*(B^2*e^2) := by ring

        _ ≤ (1/16:ℝ)*(B^2*e^2) :=
          mul_le_mul_of_nonneg_right
            (by linarith only [heSmall])
            (by positivity)

        _ = ((B^2/2)*e^2)/8 := by ring

        _ ≤ _ :=
          div_le_div_of_nonneg_right
            hVertical (by norm_num)

    have hpRe : 0 < p.re :=
      c79_upper_chart_positive_real
        C hw hp hx hy hCone

    -- The actual model radius is already
    -- beyond the turn-to-parallel cutoff.
    have hZp :
        (stop.E true).chart.Z p = w :=
      C.left w hw hp

    have hDist :=
      C.distortion 0
        (mem_closedBall_self hS.le) p hp

    rw [C.zero,sub_zero,hZp] at hDist

    have hPhysical :
        (B^2/2)*e^2 ≤ ‖w-A‖ := by

      calc
        _ ≤ w.im-S.b := hVertical

        _ ≤ _ := by
          simpa only [A,hTip,
            Complex.sub_im,cartPoint_im]
            using Complex.im_le_norm (w-A)

    have hRad :
        2*(stop.Q.C₁*e^8) ≤ ‖p‖ := by

      have hMul : stop.Q.V*(2*(stop.Q.C₁*e^8)) ≤ stop.Q.V*‖p‖ := by
        calc
          _ = (2*stop.Q.V*stop.Q.C₁*e^6)*e^2 :=
            by ring
  
          _ ≤ (B^2/4)*e^2 :=
            mul_le_mul_of_nonneg_right
              hScale (sq_nonneg e)
  
          _ ≤ (B^2/2)*e^2 :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg e)
  
          _ ≤ _ := hPhysical
  
          _ ≤ _ := hDist
      by_contra! hContra
      exact (not_lt_of_ge hMul) (mul_lt_mul_of_pos_left hContra stop.Q.V_pos)

    have hd : 0 < stop.Q.C₁*e^8 :=

      mul_pos
        (by linarith only [
          stop.Q.c₁_pos,hSmall])
        (pow_pos he 8)

    have hAngle :
        Real.pi/2 ≤
          lensTurnAngleAtSq
            (e^8) stop.Q.c₁ stop.Q.C₁
            (‖p‖^2) := by

      rw [lensTurnAngleAtSq_horizontal_end
        hd hRad]

      linarith only [
        Real.arcsin_le_pi_div_two
          (stop.Q.c₁*e^8/‖p‖)]

    have hArg :
        |p.arg| ≤ Real.pi/2 :=

      Complex.abs_arg_le_pi_div_two_iff.mpr
        hpRe.le

    -- The exact upper endpoint selector.
    rw [d8ActualStoppedOuterLensLabel_endpoint
      stop.E stop.Q stop.F (e^8) χ true
      hOrder hAbove hChart]

    change endpointTwoLipAngularRegion true
      (lensTurnAngleAtSq
        (e^8) stop.Q.c₁ stop.Q.C₁) p = none

    unfold endpointTwoLipAngularRegion

    have hPos :
        ¬ lensTurnAngleAtSq
          (e^8) stop.Q.c₁ stop.Q.C₁
          (‖p‖^2) < p.arg :=

      not_lt_of_ge
        ((abs_le.mp hArg).2.trans hAngle)

    have hNeg :
        ¬ p.arg <
          -lensTurnAngleAtSq
            (e^8) stop.Q.c₁ stop.Q.C₁
            (‖p‖^2) :=

      not_lt_of_ge
        ((neg_le_neg hAngle).trans
          (abs_le.mp hArg).1)

    simp only [if_neg hPos,if_neg hNeg]

  · -- Inactive upper chart: the literal
    -- selector itself returns none.
    simp only [d8ActualStoppedOuterLensLabel,
      if_neg hNotLower,if_pos hAbove,
      if_neg hChart]

end
end Nuttall.DeficitII
