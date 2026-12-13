import Nuttall.DeficitIIFirstModeVerticalSzego
import Nuttall.DeficitIICDDiagonal
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open scoped Interval ComplexConjugate Topology

noncomputable section

/-- Literal first-mode logarithmic error
on the existing signed Stirling sector. -/
theorem c54_firstModeLog_error
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hsector : -‖w‖/2 ≤ w.re)
    (hlarge : 144 ≤ d*‖w‖) :

    ‖firstModeLog d w -
      (7/4:ℂ)*Complex.log w‖ ≤
        110/(d*‖w‖) := by

  obtain ⟨_,hRatHalf,hGammaHalf⟩ :=
    firstMode_sector_factor_data
      hd hsector hlarge

  have hn : 0 < d*‖w‖ := by
    linarith only [hlarge]

  have hRat :
      ‖ratFactor d w-1‖ =
        1/(d*‖w‖) := by

    unfold ratFactor

    rw [show
      1-((d:ℂ)*w)⁻¹-1 =
        -((d:ℂ)*w)⁻¹ by ring,
      norm_neg,norm_inv,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hd,one_div]

  let v : ℂ := (d:ℂ)*w/4

  have hvn : ‖v‖ = d*‖w‖/4 := by
    unfold v
    rw [norm_div,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hd]
    norm_num

  have hvre : v.re = d*w.re/4 := by
    unfold v
    rw [show (4:ℂ) = ((4:ℝ):ℂ)
      by norm_num,Complex.div_ofReal_re]
    simp [Complex.mul_re]

  have hvs : -‖v‖/2 ≤ v.re := by
    rw [hvn,hvre]
    have H :=
      mul_le_mul_of_nonneg_left
        hsector hd.le
    linarith only [H]

  have hvlarge : 9 ≤ ‖v‖ := by
    rw [hvn]
    linarith only [hlarge]

  have hGamma :
      ‖gammaFactor d w-1‖ ≤
        72/(d*‖w‖) := by

    change ‖gammaRatio v-1‖ ≤ _

    calc
      _ ≤ 18/‖v‖ :=
        gammaRatio_error_sector
          hvs hvlarge
      _ = _ := by
        rw [hvn]
        field_simp [hn.ne'] <;> ring

  have hLog (u : ℂ)
      (hu : ‖u-1‖ ≤ 1/2) :
      ‖Complex.log u‖ ≤
        (3/2)*‖u-1‖ := by

    simpa only [
      show (1:ℂ)+(u-1)=u by ring]
      using
        Complex.norm_log_one_add_half_le_self
          (z := u-1) hu

  rw [show
    firstModeLog d w-
      (7/4:ℂ)*Complex.log w =
    Complex.log (ratFactor d w)+
      Complex.log (gammaFactor d w) by
        unfold firstModeLog
        ring]

  calc
    _ ≤
      ‖Complex.log (ratFactor d w)‖+
        ‖Complex.log (gammaFactor d w)‖ :=
      norm_add_le _ _

    _ ≤
      (3/2)*(1/(d*‖w‖))+
        (3/2)*(72/(d*‖w‖)) :=
      add_le_add
        (by simpa only [hRat] using
          hLog _ hRatHalf)
        ((hLog _ hGammaHalf).trans
          (mul_le_mul_of_nonneg_left
            hGamma (by norm_num)))

    _ ≤ _ := by
      have H : 0 ≤ (d*‖w‖)⁻¹ :=
        inv_nonneg.mpr hn.le
      simp only [div_eq_mul_inv]
      nlinarith only [H]

/-- Transfer the literal log error through
the actual curved-cut Szego integral.

Works on BOTH exterior wings, including
the shifted physical saddle, without
replacing it by a point on the old ray. -/
theorem c54_szegoExponent_error
    {a b d δ L r : ℝ}
    {χ χ' : ℝ → ℝ} {w : ℂ}

    (hb : 0 < b)
    (hd : 0 < d)
    (hδ : 0 < δ)
    (hL : 0 ≤ L)
    (hr : 0 < r)
    (hlarge : 144 ≤ d*δ)

    (hcont :
      ContinuousOn χ (Icc (-b) b))

    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y)

    (hc :
      ContinuousOn χ' (Ioo (-b) b))

    (hder : ∀ y ∈ Ioo (-b) b,
      |χ' y| ≤ L)

    (hsource : ∀ y ∈ Icc (-b) b,
      δ ≤ ‖cartPoint (χ y) y‖ ∧
      -‖cartPoint (χ y) y‖/2 ≤ χ y)

    (hgap : b+r ≤ |w.im|) :

    ‖szegoExponent a b χ χ'
        (firstModeLog d) w -
      szegoExponent a b χ χ'
        (fun v => (7/4:ℂ)*Complex.log v) w‖

      ≤ ‖curvedRoot a b χ w‖ *
        (55*(L+1)/(d*δ*r)) := by

  let γ (y : ℝ) :=
    cartPoint (χ y) y

  let P :=
    curvedPlusDensity a b χ χ' w

  let g₀ (v : ℂ) :=
    (7/4:ℂ)*Complex.log v

  let f (y : ℝ) :=
    (firstModeLog d (γ y)-g₀ (γ y))*P y

  let A := (110/(d*δ))*(L+1)/r

  have horder : -b ≤ b := by linarith

  have hOff : w ∉ curvedCut b χ := by
    intro H
    have H' := abs_le.mpr H.1
    linarith only [H',hgap,hr]

  have hDomain (y : ℝ)
      (hy : y ∈ Icc (-b) b) :
      γ y ∈ firstModeLogDomain d := by

    obtain ⟨hn,hs⟩ := hsource y hy

    exact firstModeLogDomain_of_sector hd
      (by simpa only [γ,cartPoint_re] using hs)
      (hlarge.trans
        (mul_le_mul_of_nonneg_left hn hd.le))

  have hγ :
      ContinuousOn γ (Icc (-b) b) := by
    unfold γ cartPoint
    exact
      (Complex.continuous_ofReal.comp_continuousOn
        hcont).add
      (continuousOn_const.mul
        Complex.continuous_ofReal.continuousOn)

  have hCd :
      ContinuousOn
        (fun y => firstModeLog d (γ y))
        (Icc (-b) b) :=
    (firstModeLog_analyticOnNhd hd
      ).continuousOn.comp'
        hγ hDomain

  have hC₀ :
      ContinuousOn
        (fun y => g₀ (γ y))
        (Icc (-b) b) := by

    apply continuousOn_const.mul

    exact hγ.clog (fun y hy => (hDomain y hy).1)

  -- B18 provides the actual Cauchy density.
  have hP :
      IntervalIntegrable P volume (-b) b :=
    (curvedCauchyIntegral_hasDerivAt
      hb hcont hχ hc hder hOff).1

  have hId :
      IntervalIntegrable
        (fun y => firstModeLog d (γ y)*P y)
        volume (-b) b :=
    hP.continuousOn_mul
      (by rwa [uIcc_of_le horder])

  have hI₀ :
      IntervalIntegrable
        (fun y => g₀ (γ y)*P y)
        volume (-b) b :=
    hP.continuousOn_mul
      (by rwa [uIcc_of_le horder])

  have hMajor :
      IntegrableOn
        (fun y => A*arcsineWeight b y)
        (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le
      horder (by finiteness)
      (by finiteness)).mp
        ((arcsineWeight_integrable hb).const_mul A)

  have hPoint :
      ∀ᵐ y ∂volume.restrict (Ioo (-b) b),
        ‖f y‖ ≤ A*arcsineWeight b y := by

    filter_upwards [
      ae_restrict_mem
        (μ := volume) measurableSet_Ioo]
      with y hy

    have hy' := Ioo_subset_Icc_self hy

    obtain ⟨hn,hs⟩ := hsource y hy'

    have hLog :
        ‖firstModeLog d (γ y)-
          g₀ (γ y)‖ ≤ 110/(d*δ) :=
      (c54_firstModeLog_error hd
        (by simpa only [γ,cartPoint_re] using hs)
        (hlarge.trans
          (mul_le_mul_of_nonneg_left
            hn hd.le))).trans
        (div_le_div_of_nonneg_left
          (by norm_num) (mul_pos hd hδ)
          (mul_le_mul_of_nonneg_left hn hd.le))

    -- Exact distance to the shifted saddle.
    have hDist : r ≤ ‖γ y-w‖ := by

      have hY : |y| ≤ b :=
        abs_le.mpr hy'

      have H := abs_add_le y (w.im-y)

      rw [show y+(w.im-y)=w.im by ring,
        abs_sub_comm w.im y] at H

      have H' : r ≤ |y-w.im| := by
        linarith only [hgap,hY,H]

      exact H'.trans
        (by simpa only [
          Complex.sub_im,γ,cartPoint_im]
          using Complex.abs_im_le_norm (γ y-w))

    have hNum :=
      curvedCauchyNumerator_arcsine_bound
        hb hy (hχ y hy) (hder y hy)

    have hEq :
        f y =
          ((firstModeLog d (γ y)-g₀ (γ y))*
            curvedCauchyNumerator
              a b χ χ' y)/(γ y-w) := by

      unfold f P γ curvedPlusDensity
        curvedCauchyNumerator

      simp only [mul_inv_rev,div_eq_mul_inv]
      ring

    rw [hEq,norm_div,norm_mul]

    calc
      _ ≤
        (‖firstModeLog d (γ y)-g₀ (γ y)‖*
          ‖curvedCauchyNumerator
            a b χ χ' y‖)/r :=
        div_le_div_of_nonneg_left
          (by positivity) hr hDist

      _ ≤
        ((110/(d*δ))*
          ((L+1)*arcsineWeight b y))/r :=
        div_le_div_of_nonneg_right
          (mul_le_mul hLog hNum
            (norm_nonneg _) (by positivity))
          hr.le

      _ = _ := by unfold A; ring

  have hInt :
      ‖∫ y in (-b)..b,f y‖ ≤ A*Real.pi := by

    rw [intervalIntegral.integral_of_le horder,
      integral_Ioc_eq_integral_Ioo]

    calc
      _ ≤ ∫ y in Ioo (-b) b,
          A*arcsineWeight b y :=
        MeasureTheory.norm_integral_le_of_norm_le
          hMajor hPoint

      _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le horder,
          intervalIntegral.integral_const_mul,
          arcsineWeight_intervalIntegral hb]

  have hDiff :
      szegoExponent a b χ χ'
          (firstModeLog d) w -
        szegoExponent a b χ χ' g₀ w =

      curvedRoot a b χ w *
        ((∫ y in (-b)..b,f y)/
          (2*(Real.pi:ℂ)*I)) := by

    unfold szegoExponent

    rw [← mul_sub,← sub_div,
      ← intervalIntegral.integral_sub hId hI₀]

    have hIntegrand :
        (fun y => firstModeLog d (γ y) * P y - g₀ (γ y) * P y) = f := by
      funext y
      unfold f
      ring
    rw [hIntegrand]

  rw [hDiff,norm_mul,norm_div]

  have hden :
      ‖(2:ℂ)*(Real.pi:ℂ)*I‖ =
        2*Real.pi := by
    simp [Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]

  rw [hden]

  calc
    _ ≤ ‖curvedRoot a b χ w‖ *
          ((A*Real.pi)/(2*Real.pi)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          hInt (by positivity))
        (norm_nonneg _)

    _ = _ := by
      unfold A
      field_simp [
        hd.ne',hδ.ne',hr.ne',
        Real.pi_ne_zero] <;> ring

end
end Nuttall.DeficitII
