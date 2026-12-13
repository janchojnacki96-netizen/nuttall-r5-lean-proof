import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIMellinActualOffRayAnalytic
import Nuttall.DeficitICauchyRayUniformFarField
import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitIOuterPhysicalPrefactor
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

/-- Public L1 version of the existing private
    Cauchy derivative lemma from Part I.

    The original measure and density are
    retained. The target derivative has
    positive sign. -/
set_option backward.isDefEq.respectTransparency.types false in
theorem cauchySourceTransform_hasDerivAt_l1_B18
    {μ : Measure ℝ}
    {γ g : ℝ → ℂ}
    (hγ : Measurable γ)
    (hg : Integrable g μ)
    {w : ℂ} {δ : ℝ}
    (hδ : 0 < δ)
    (hgap : ∀ᵐ y ∂μ, δ ≤ ‖γ y-w‖) :
    HasDerivAt
      (cauchySourceTransform μ γ g)
      (∫ y, g y/(γ y-w)^2 ∂μ) w := by

  let F (z : ℂ) (y : ℝ) :=
    g y/(γ y-z)

  let F' (z : ℂ) (y : ℝ) :=
    g y/(γ y-z)^2

  let B := Metric.ball w (δ/2)

  have hB : B ∈ 𝓝 w :=
    Metric.ball_mem_nhds _ (half_pos hδ)

  have hF (z : ℂ) :
      AEStronglyMeasurable (F z) μ := by

    simpa only [F,div_eq_mul_inv,
      Pi.mul_def,Pi.inv_apply,Pi.sub_apply]
      using hg.aestronglyMeasurable.mul
        ((hγ.sub
          (measurable_const (a := z))).inv.
            aestronglyMeasurable)

  have hF' :
      AEStronglyMeasurable (F' w) μ := by

    simpa only [F',div_eq_mul_inv,
      Pi.mul_def,Pi.inv_apply,Pi.sub_apply,
      Pi.pow_apply]
      using hg.aestronglyMeasurable.mul
        (((hγ.sub
          (measurable_const (a := w))).
            pow_const 2).inv.aestronglyMeasurable)

  have hI : Integrable (F w) μ :=
    (cauchySourceTransform_integrable_norm_of_gap
      hγ hg hδ hgap).1

  have hgapB
      (y : ℝ) (hy : δ ≤ ‖γ y-w‖)
      (z : ℂ) (hz : z ∈ B) :
      δ/2 ≤ ‖γ y-z‖ := by

    have H := norm_sub_le (γ y-z) (w-z)

    rw [sub_sub_sub_cancel_right,
      norm_sub_rev w z] at H

    have hdist : ‖z-w‖ < δ/2 := by
      simpa only [B,Metric.mem_ball,dist_eq_norm]
        using hz

    linarith only [H,hy,hdist]

  have hDom :
      ∀ᵐ y ∂μ, ∀ z ∈ B,
        ‖F' z y‖ ≤ ‖g y‖/(δ/2)^2 := by

    filter_upwards [hgap] with y hy z hz

    have H := hgapB y hy z hz

    simp only [F',norm_div,norm_pow]

    exact
      div_le_div_of_nonneg_left
        (norm_nonneg _) (by positivity)
        (pow_le_pow_left₀
          (half_pos hδ).le H 2)

  have hDeriv :
      ∀ᵐ y ∂μ, ∀ z ∈ B,
        HasDerivAt
          (fun z => F z y)
          (F' z y) z := by

    filter_upwards [hgap] with y hy z hz

    have hNZ : γ y-z ≠ 0 :=
      norm_ne_zero_iff.mp
        ((half_pos hδ).trans_le
          (hgapB y hy z hz)).ne'

    have H :=
      (((hasDerivAt_const z (γ y)).sub
        (hasDerivAt_id z)).inv hNZ).const_mul
          (g y)

    simpa only [F,F',zero_sub,neg_neg,
      div_eq_mul_inv,neg_div,mul_comm (g y),
      Pi.sub_apply,id_eq,Pi.inv_apply,one_mul]
      using H

  have hMain :
      Integrable (F' w) μ ∧
      HasDerivAt
        (fun z : ℂ => ∫ y, F z y ∂μ)
        (∫ y, F' w y ∂μ) w :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      hB (Eventually.of_forall hF) hI hF'
      hDom (hg.norm.div_const ((δ/2)^2))
      hDeriv

  unfold cauchySourceTransform
  exact hMain.2

/-- Actual signed homogeneous Y2 is analytic
    off its whole original physical source.

    Integrability is precisely the output
    of signed B12c. -/
theorem firstModeY₂_analyticOnNhd_signed
    {q p : ℕ} {a b d ε : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (hb : 0 < b)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hI : Integrable
      (firstModeSourceDensity
        q p a b d ε χ c)) :
    AnalyticOnNhd ℂ
      (firstModeY₂ q p a b d ε χ c)
      (range (physicalMomentPoint a b χ))ᶜ := by

  apply DifferentiableOn.analyticOnNhd _
    (physicalMomentPoint_isClosed_range
      hχ hEnds).isOpen_compl

  intro w hw

  have hoff :
      w ∉ range (physicalMomentPoint a b χ) :=
    hw

  obtain ⟨δ,hδ,hgap⟩ :=
    physicalMomentPoint_positive_clearance
      hb hχ hEnds hoff

  have hγ :=
    physicalMomentPoint_continuous hχ hEnds

  have hD :=
    cauchySourceTransform_hasDerivAt_l1_B18
      hγ.measurable hI hδ
      (Eventually.of_forall hgap)

  unfold firstModeY₂

  exact
    (hD.const_mul
      (cauchyArcCauchyScale 1)).
        differentiableAt.differentiableWithinAt

/-- GLOBAL analyticity of the literal F-Szego
    factor away from the actual compact cut.

    No convex analytic neighborhood containing
    the entire cut is required.

    Only the weighted source L1 norm and
    a positive local target gap are used. -/
theorem firstModeSzego_analyticOnNhd_signed
    {a b Xr L η B G d : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d) U V W) :
    AnalyticOnNhd ℂ
      (szegoFunction a b χ (deriv χ)
        (firstModeLog d))
      (curvedCut b χ)ᶜ := by

  let K := curvedCut b χ
  let J := Ioo (-b) b
  let μ : Measure ℝ := volume.restrict J

  let γ := physicalMomentPoint a b χ

  let Ψ :=
    szegoWeightedNumerator a b χ (deriv χ)
      (firstModeLog d)

  let C := cauchySourceTransform μ γ Ψ

  have hb : 0 < b := HS.graph.height_pos
  have horder : -b ≤ b := by linarith

  have hEnds :
      χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  have hγ : Continuous γ :=
    physicalMomentPoint_continuous
      HS.graph.graph_cont hEnds

  have hγK (y : ℝ) (hy : y ∈ J) :
      γ y ∈ K := by

    have hy' : y ∈ Ioo (-b) b := hy

    change
      physicalMomentPoint a b χ y ∈
        curvedCut b χ

    rw [physicalMomentPoint,if_pos hy']

    exact
      ⟨by
        simpa only [cartPoint_im] using
          Ioo_subset_Icc_self hy',
       by simp only [cartPoint_re,cartPoint_im]⟩

  have hΨ : Integrable Ψ μ := by

    exact
      (intervalIntegrable_iff_integrableOn_Ioo_of_le
        horder (by finiteness)
        (by finiteness)).mp
          (szegoExponentInfinity_bound_of_local_data
            HS).1

  have hopen : IsOpen Kᶜ :=
    (curvedCut_closed
      HS.graph.graph_cont).isOpen_compl

  have hC : AnalyticOnNhd ℂ C Kᶜ := by

    apply DifferentiableOn.analyticOnNhd _
      hopen

    intro w hw

    obtain ⟨δ,hδ,hball⟩ :=
      Metric.isOpen_iff.mp hopen w hw

    have hgap :
        ∀ᵐ y ∂μ, δ ≤ ‖γ y-w‖ := by

      filter_upwards
        [ae_restrict_mem
          (μ := volume)
          (s := J) measurableSet_Ioo]
        with y hy

      apply le_of_not_gt

      intro H

      have hmem : γ y ∈ Metric.ball w δ :=
        Metric.mem_ball.mpr
          (by simpa only [dist_eq_norm] using H)

      exact (hball hmem) (hγK y hy)

    have hD :=
      cauchySourceTransform_hasDerivAt_l1_B18
        hγ.measurable hΨ hδ hgap

    exact hD.differentiableAt.differentiableWithinAt

  have hT :=
    curvedRoot_holomorphic
      hb HS.graph.graph_cont
      HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1)

  /- The use of gamma in the restricted integral
     is EXACT: on J it is the compact cut.
     The two exterior tails have zero mu mass. -/

  have hEq (z : ℂ) :
      szegoExponent a b χ (deriv χ)
        (firstModeLog d) z =
      curvedRoot a b χ z *
        (C z/(2*(Real.pi:ℂ)*I)) := by

    have hInt :
        (∫ y in (-b)..b,
          firstModeLog d (cartPoint (χ y) y) *
            curvedPlusDensity
              a b χ (deriv χ) z y) =
        C z := by

      rw [intervalIntegral.integral_of_le horder,
        integral_Ioc_eq_integral_Ioo]

      unfold C cauchySourceTransform

      apply setIntegral_congr_fun measurableSet_Ioo

      intro y hy

      simp only [γ,physicalMomentPoint,
        if_pos hy,Ψ,szegoWeightedNumerator,
        curvedPlusDensity,curvedCauchyNumerator,
        mul_inv_rev,div_eq_mul_inv]

      ring

    unfold szegoExponent
    rw [hInt]

  intro w hw

  have hE :
      AnalyticAt ℂ
        (szegoExponent a b χ (deriv χ)
          (firstModeLog d)) w := by

    have H :=
      (hT w hw).mul
        ((hC w hw).div_const
          (c := (2*(Real.pi:ℂ)*I)))

    exact H.congr
      (Eventually.of_forall
        (fun z => (hEq z).symm))

  unfold szegoFunction

  exact hE.cexp'

end
end Nuttall.DeficitII
