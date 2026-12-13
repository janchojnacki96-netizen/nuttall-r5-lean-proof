import Nuttall.DeficitIIInhomogeneousPointCorrection
import Nuttall.DeficitIISameStationaryShift
import Nuttall.DeficitICauchyNormalKernels
import Nuttall.DeficitID10ActualStoppedPointNonzero
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- Literal C56 test on one actual infinite
native ray, at either physical saddle.

The horizontal separation comes from A49.
The complete ray is retained. -/
theorem c62_native_ray_test_budget
    {e lam B : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (stop : D10ActualStoppedContour)

    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent →
      D8StoppedContinuationDirection)

    (lower tip : Bool)

    (he : 0 < e)
    (hB : 0 < B)

    (hRadius :
      ∀ j : Bool, (stop.E j).ρ = e^8)

    (hTip :
      ∀ j, (stop.E j).chart.tip =
        cartPoint S.a
          (if j then S.b else -S.b))

    -- Exact lower displacement from A49.
    (hShift :
      (3/2)*B^2*e^3 ≤
        (c18W S.a S.b z).re-S.a) :

    let w := c18W S.a S.b z
    let v := if lower then conj w else w

    let i : D8StoppedArcIndex
        stop.E stop.N stop.R :=
      ⟨.inl (tip,.inr none),
        ⟨0,by change 0 < 1; decide⟩⟩

    let A := d10StoppedSource
      stop.E stop.N stop.R i

    let σ : ℂ :=
      (d10StoppedOrientation circle kind i : ℝ)

    ∃ hoff : v ∉ A.closedSource,

      ‖c56PointTest A σ v hoff‖^2 ≤
        1/(4*Real.pi*(v.re-S.a)) ∧

      ‖c56PointTest A σ v hoff‖^2 ≤
        1/(6*Real.pi*B^2*e^3) := by

  intro w v i A σ

  let d := v.re-S.a

  let τ := if tip
    then S.b+e^8-v.im
    else S.b+e^8+v.im

  have hdLo : (3/2)*B^2*e^3 ≤ d := by
    cases lower <;>
      simpa [d,v,w,Complex.conj_re]
        using hShift

  have hd : 0 < d :=
    (show 0 < (3/2)*B^2*e^3
      by positivity).trans_le hdLo

  -- Original native ray parametrization.
  have hPoint (t : ℝ)
      (ht : t ∈ A.support) :

      A.point t =
        cartPoint S.a
          (if tip then S.b+e^8+t
            else -S.b-e^8-t) := by

    have hs :
        t ∈ (stop.E tip).support
          (.inr none) := by

      rw [← (stop.E tip).analyticSource_support]

      exact ht

    change
      ((stop.E tip).analyticSource
        (.inr none)).point t = _

    rw [(stop.E tip).analyticSource_point
      (.inr none) hs]

    change (stop.E tip).outRay t = _

    unfold CauchyLensEndpointAssemblyData.outRay
      cauchyCircleOutRay

    rw [hTip tip,stop.hOut tip,hRadius tip]

    cases tip <;>
      apply Complex.ext <;>
      simp [cartPoint_re,cartPoint_im,
        Complex.mul_re,Complex.mul_im] <;>
      rw [← Complex.ofReal_pow] <;> simp only [Complex.ofReal_re, Complex.ofReal_im] <;> ring

  have hTangent (t : ℝ) :
      ‖A.tangent t‖ = 1 := by

    change ‖(stop.E tip).o‖ = 1

    exact (stop.E tip).o_unit

  have hσ : ‖σ‖ = 1 := by

    cases tip <;>
      simp [σ,i,d10StoppedOrientation,
        d8StoppedContourOrientation]

  -- Actual positive distance from the
  -- entire ray, including its closure.
  have hGap (t : ℝ)
      (ht : t ∈ A.support) :
      d ≤ ‖A.point t-v‖ := by

    have H :=
      Complex.abs_re_le_norm (A.point t-v)

    rw [hPoint t ht,
      Complex.sub_re,cartPoint_re,
      show S.a-v.re = -d by unfold d; ring,
      abs_neg,abs_of_pos hd] at H

    rw [hPoint t ht]
    exact H

  have hoff : v ∉ A.closedSource :=
    A.notMem_closedSource_of_lowerGap
      hd hGap

  let T := c56PointTest A σ v hoff

  -- Preserve the exact denominator.
  have hDen (t : ℝ)
      (ht : t ∈ A.support) :

      ‖A.point t-v‖^2 =
        d^2+(t+τ)^2 := by

    rw [Complex.sq_norm,
      Complex.normSq_apply,
      hPoint t ht,
      Complex.sub_re,Complex.sub_im,
      cartPoint_re,cartPoint_im]

    cases tip <;>
      simp [d,τ] <;> ring

  have hScale :
      ‖cauchyArcCauchyScale σ‖ =
        (2*Real.pi)⁻¹ := by

    rw [cauchyArcCauchyScale,
      norm_div,hσ,norm_mul,
      Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos
        (by positivity : 0 < 2*Real.pi),
      one_div]

  -- Use the already verified Poisson mass.
  -- No new improper integral is proved.
  let Q (t : ℝ) :=
    (1/(2*Real.pi*d)) *
      cauchyNormalPoisson d (t+τ)

  have hMass := cauchyNormalPoisson_mass hd

  have hMP :
      MeasurePreserving
        (fun t : ℝ => t+τ)
        volume volume :=
    measurePreserving_add_right volume τ

  have hEmb :
      MeasurableEmbedding
        (fun t : ℝ => t+τ) :=
    (Homeomorph.addRight τ
      ).isClosedEmbedding.measurableEmbedding

  have hQI : Integrable Q volume := by

    unfold Q

    exact
      ((hMP.integrable_comp
        hMass.1.aestronglyMeasurable
        ).2 hMass.1).const_mul _

  have hQmass :
      (∫ t : ℝ,Q t) =
        1/(4*Real.pi*d) := by

    unfold Q

    rw [integral_const_mul,
      hMP.integral_comp hEmb
        (cauchyNormalPoisson d),
      hMass.2]

    field_simp [hd.ne',Real.pi_ne_zero] <;>
      ring

  -- Exact square of the existing test
  -- on its original source support.
  have hTestPoint (t : ℝ)
      (ht : t ∈ A.support) :

      ‖c56TestFunction A σ v t‖^2 =
        Q t := by

    rw [c56TestFunction,
      indicator_of_mem ht,
      Complex.norm_conj,
      norm_mul,norm_div,
      hScale,hTangent,
      mul_pow,div_pow,one_pow,
      hDen t ht]

    unfold Q cauchyNormalPoisson

    field_simp [
      hd.ne',Real.pi_ne_zero,
      show d^2+(t+τ)^2 ≠ 0
        by positivity,
      show (t+τ)^2+d^2 ≠ 0
        by positivity] <;> ring

  have hAE :
      (T : ℝ → ℂ) =ᵐ[volume]
        c56TestFunction A σ v :=
    (c56_test_memLp A σ v hoff).coeFn_toLp

  have hTI :
      Integrable (fun t : ℝ => ‖T t‖^2)
        volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable T)).mp
        (Lp.memLp T)

  have hMajor :
      ∀ᵐ t : ℝ ∂volume,
        ‖T t‖^2 ≤ Q t := by

    filter_upwards [hAE] with t ht

    rw [ht]

    by_cases hs : t ∈ A.support

    · exact (hTestPoint t hs).le

    · rw [c56TestFunction,
        indicator_of_notMem hs,
        norm_zero,zero_pow (by decide)]

      exact mul_nonneg
        (by positivity)
        (cauchyNormalPoisson_nonneg hd _)

  -- The actual L² energy of the C56 test.
  have hEnergy :
      ‖T‖^2 = ∫ t : ℝ, ‖T t‖^2 := by

    calc
      _ = (inner ℂ T T).re :=
        InnerProductSpace.norm_sq_eq_re_inner
          (𝕜 := ℂ) T

      _ = _ := by

        rw [MeasureTheory.L2.inner_def]

        have H :=
          Complex.reCLM.integral_comp_comm
            (MeasureTheory.L2.integrable_inner
              (𝕜 := ℂ) T T)

        calc
          _ = ∫ t : ℝ,
                (inner ℂ (T t) (T t)).re := by
            simpa only [
              Function.comp_def,
              Complex.reCLM_apply]
              using H.symm

          _ = _ := by
            apply integral_congr_ae
            filter_upwards with t
            exact
              (InnerProductSpace.norm_sq_eq_re_inner
                (𝕜 := ℂ) (T t)).symm

  have hBound :
      ‖T‖^2 ≤ 1/(4*Real.pi*d) := by

    rw [hEnergy,← hQmass]

    exact integral_mono_ae hTI hQI hMajor

  refine ⟨hoff,hBound,hBound.trans ?_⟩

  apply div_le_div_of_nonneg_left
    (by norm_num)
    (by positivity)

  calc
    6*Real.pi*B^2*e^3 =
      (4*Real.pi)*((3/2)*B^2*e^3) :=
        by ring

    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        hdLo (by positivity)

end
end Nuttall.DeficitII
