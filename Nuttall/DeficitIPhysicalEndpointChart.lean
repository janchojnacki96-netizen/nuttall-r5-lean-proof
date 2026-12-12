import Nuttall.DeficitILocalGDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

namespace Nuttall.DeficitI.PhysicalEndpointChart

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointMultiplier
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointLogDifference
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative
open scoped Interval Topology

noncomputable section

/-- Analytic local inverse at a simple zero.
Both inverse identities are local statements. -/
theorem analytic_inverse_at_zero
    {L : ℂ → ℂ} {d : ℂ}
    (hL : AnalyticAt ℂ L 0)
    (hzero : L 0 = 0)
    (hd : HasDerivAt L d 0)
    (hd0 : d ≠ 0) :
    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧
      Z 0 = 0 ∧
      HasDerivAt Z d⁻¹ 0 ∧
      (∀ᶠ ξ in 𝓝 (0:ℂ), Z (L ξ) = ξ) ∧
      (∀ᶠ ζ in 𝓝 (0:ℂ), L (Z ζ) = ζ) := by

  have hn : deriv L 0 ≠ 0 := by
    rw [hd.deriv]
    exact hd0

  let Z : ℂ → ℂ :=
    hL.hasStrictDerivAt.localInverse
      L (deriv L 0) 0 hn

  have hZa : AnalyticAt ℂ Z 0 := by
    have H : AnalyticAt ℂ Z (L 0) :=
      hL.analyticAt_localInverse hn
    rwa [hzero] at H

  have hleft :
      ∀ᶠ ξ in 𝓝 (0:ℂ), Z (L ξ) = ξ :=
    hL.hasStrictDerivAt.eventually_left_inverse hn

  have hright :
      ∀ᶠ ζ in 𝓝 (0:ℂ), L (Z ζ) = ζ := by

    have H :
        ∀ᶠ ζ in 𝓝 (L 0), L (Z ζ) = ζ :=
      hL.hasStrictDerivAt.eventually_right_inverse hn

    rwa [hzero] at H

  have hZ0 : Z 0 = 0 := by
    have H := hleft.self_of_nhds
    rwa [hzero] at H

  have hZd : HasDerivAt Z d⁻¹ 0 := by

    have H :
        HasDerivAt Z (deriv L 0)⁻¹ (L 0) :=
      (hL.hasStrictDerivAt.to_localInverse
        hn).hasDerivAt

    rwa [hzero, hd.deriv] at H

  exact ⟨Z,hZa,hZ0,hZd,hleft,hright⟩

/-- Actual physical endpoint chart.

All phase and chart identities hold on
a common disk. The inverse is analytic
and takes a smaller image disk back into
the physical chart domain.

No identification with the negative ray
of the physical graph K is asserted here. -/
theorem physical_endpoint_chart
    {a b u h R lam ε σ : ℝ}
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (hσ : σ = 1 ∨ σ = -1)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε)) :

    let A := endpointPoint a b σ
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b σ
    let κ := (σ:ℂ)*(Real.pi:ℂ)*Complex.I
    let H := endpointH c B₀
      (fun ξ => phaseM u h R ε (A+ξ))
    let L := chartL H κ
    let d := (chartScale H κ 0)^2
    let Φ := physicalLocalPhase
      a u h R lam ε A c B₀

    0 < (H 0).re ∧
    AnalyticAt ℂ L 0 ∧
    L 0 = 0 ∧
    HasDerivAt L d 0 ∧
    d ≠ 0 ∧

    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧
      Z 0 = 0 ∧
      HasDerivAt Z d⁻¹ 0 ∧

      ∃ r > 0,

        (∀ ξ ∈ ball (0:ℂ) (r^2),
          AnalyticAt ℂ H ξ ∧
          AnalyticAt ℂ L ξ ∧
          0 < (chartQ H ξ).re ∧
          Z (L ξ) = ξ) ∧

        (∀ v ∈ ball (0:ℂ) r,
          HasDerivAt Φ
            (2*v^2*H (v^2)) v ∧
          Φ v = liftedPhase H v ∧
          coverL H κ v ^ 2 = L (v^2) ∧
          coverL H κ v ^ 3 =
            -(3/4 : ℂ)*Φ v) ∧

        ∃ s > 0, ∀ ζ ∈ ball (0:ℂ) s,
          AnalyticAt ℂ Z ζ ∧
          Z ζ ∈ ball (0:ℂ) (r^2) ∧
          L (Z ζ) = ζ := by

  intro A c B₀ κ H L d Φ

  have hAre : A.re = a := rfl

  have hAim : 0 < |A.im| := by
    rcases hσ with hs | hs <;>
      simp [A, endpointPoint, hs,
        abs_of_pos hb, hb]

  have hA :
      (A-(a:ℂ))^2 =
        -(4*(u:ℂ)*(h:ℂ)) := by

    rcases hσ with hs | hs <;>
      apply Complex.ext <;>
      simp [A, endpointPoint, hs,
        pow_two, Complex.sub_re,
        Complex.sub_im, Complex.mul_re,
        Complex.mul_im] <;>
      nlinarith [hb2]

  have hc0 : c ≠ 0 := by

    have hne : A-(a:ℂ) ≠ 0 := by
      intro H'
      have hi := congrArg Complex.im H'
      have hi' : A.im = 0 := by
        simpa using hi
      exact (abs_pos.mp hAim) hi'

    exact mul_ne_zero
      (by norm_num : (2:ℂ) ≠ 0) hne

  have hB : B₀^2 = c := by

    rcases hσ with hs | hs <;>
      apply Complex.ext <;>
      simp [B₀, c, A, endpointPoint,
        endpointFactor, hs, pow_two,
        Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt hb.le]

  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with hs | hs <;>
      simp [κ, hs, Complex.exp_neg_pi_mul_I,
        Complex.exp_pi_mul_I]

  -- Actual multiplier, not an assumed analytic germ.
  have hm : AnalyticAt ℂ
      (fun ξ => phaseM u h R ε (A+ξ)) 0 :=
    phaseM_analytic_at_endpoint
      hu hh
      (by rw [hAre]; exact ha0)
      hAim

  have hHa : AnalyticAt ℂ H 0 :=
    endpointH_analytic hm

  have hH0 : 0 < (H 0).re := by

    have H' := endpoint_B0_phaseM_re_pos
      ha0 hb hu hh hR he hσ

    simpa [H, endpointH, rootFactor_zero,
      A, B₀] using H'

  -- Construct the actual analytic Airy chart.
  obtain ⟨hLa,hL0,hLd,hd0⟩ :=
    endpoint_chart_local κ hHa hH0

  obtain ⟨Z,hZa,hZ0,hZd,hleft,hright⟩ :=
    analytic_inverse_at_zero hLa hL0 hLd hd0

  have hQa : AnalyticAt ℂ (chartQ H) 0 :=
    analyticAt_const.mul (radialJ_analytic hHa)

  have hQ0 : 0 < (chartQ H 0).re := by
    rw [chartQ_zero,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re]
    positivity

  have hQc : ContinuousAt
      (fun ξ => (chartQ H ξ).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      hQa.continuousAt

  have hQev :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (chartQ H ξ).re :=
    continuousAt_const.eventually_lt hQc hQ0

  -- A disk in the original chart coordinate.
  have hlocal :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        AnalyticAt ℂ H ξ ∧
        AnalyticAt ℂ L ξ ∧
        0 < (chartQ H ξ).re ∧
        Z (L ξ) = ξ := by

    filter_upwards [
      hHa.eventually_analyticAt,
      hLa.eventually_analyticAt,
      hQev, hleft]
      with ξ hH' hL' hQ' hZ'

    exact ⟨hH',hL',hQ',hZ'⟩

  obtain ⟨ρ,hρ,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hlocal

  -- Reuse the two previously compiled disks.
  obtain ⟨rG,hrG,hG⟩ :=
    liftedG_derivatives_local
      (A := A) (c := c) (B₀ := B₀)
      hu hR hRsum hlam ha hAre hA
      rfl hc0 hB

  obtain ⟨rD,hrD,hD⟩ :=
    lifted_log_difference_local
      (A := A) (c := c) (B₀ := B₀)
      hu ha hAre hA rfl hc0 hB

  let r : ℝ :=
    min (min rG rD) (min 1 ρ)

  have hr : 0 < r :=
    lt_min (lt_min hrG hrD)
      (lt_min (by norm_num) hρ)

  have hrG' : r ≤ rG :=
    (min_le_left _ _).trans
      (min_le_left _ _)

  have hrD' : r ≤ rD :=
    (min_le_left _ _).trans
      (min_le_right _ _)

  have hr₁ : r ≤ 1 :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hrρ : r ≤ ρ :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  have hr₂ : r^2 ≤ ρ := by
    nlinarith [
      mul_nonneg hr.le
        (sub_nonneg.mpr hr₁)]

  have hchart :
      ∀ ξ ∈ ball (0:ℂ) (r^2),
        AnalyticAt ℂ H ξ ∧
        AnalyticAt ℂ L ξ ∧
        0 < (chartQ H ξ).re ∧
        Z (L ξ) = ξ :=
    fun ξ hξ =>
      hball ξ (ball_subset_ball hr₂ hξ)

  have hHcont : ContinuousOn H
      (ball (0:ℂ) (r^2)) := by
    intro ξ hξ
    exact (hchart ξ hξ).1.continuousAt.continuousWithinAt

  -- The actual physical phase derivative.
  have hΦder :
      ∀ v ∈ ball (0:ℂ) r,
        HasDerivAt Φ
          (2*v^2*H (v^2)) v := by

    intro v hv

    obtain ⟨hp,hq⟩ :=
      hG v (ball_subset_ball hrG' hv)

    obtain ⟨_,_,hrat,hlog⟩ :=
      hD v (ball_subset_ball hrD' hv)

    exact physical_phase_deriv_of_sheets
      hp hq hrat hlog

  have hphase :
      ∀ v ∈ ball (0:ℂ) r,
        HasDerivAt Φ (2*v^2*H (v^2)) v ∧
        Φ v = liftedPhase H v ∧
        coverL H κ v ^ 2 = L (v^2) ∧
        coverL H κ v ^ 3 =
          -(3/4 : ℂ)*Φ v := by

    intro v hv

    have hvn : ‖v‖ < r := by
      simpa [mem_ball, dist_eq_norm] using hv

    have hv₂ : v^2 ∈ ball (0:ℂ) (r^2) := by
      rw [mem_ball, dist_eq_norm,
        sub_zero, norm_pow]
      nlinarith [
        mul_pos (sub_pos.mpr hvn)
          (show 0 < r+‖v‖ by positivity)]

    have hQr := (hchart (v^2) hv₂).2.2.1

    have hQne : chartQ H (v^2) ≠ 0 := by
      intro H'
      rw [H', Complex.zero_re] at hQr
      exact (lt_irrefl _ hQr)

    have hEq : Φ v = liftedPhase H v :=
      physicalLocalPhase_eq_radial
        hr hv hΦder hHcont

    refine ⟨hΦder v hv, hEq,
      coverL_square H κ v, ?_⟩

    rw [hEq]
    exact coverL_cube hκ hQne

  -- An image disk whose inverse stays
  -- inside the common original chart disk.
  have hZmem :
      Z 0 ∈ ball (0:ℂ) (r^2) := by
    rw [hZ0]
    exact mem_ball_self (by positivity)

  have hZev :
      ∀ᶠ ζ in 𝓝 (0:ℂ),
        Z ζ ∈ ball (0:ℂ) (r^2) :=
    hZa.continuousAt.eventually_mem
      (Metric.isOpen_ball.mem_nhds hZmem)

  have himage :
      ∀ᶠ ζ in 𝓝 (0:ℂ),
        AnalyticAt ℂ Z ζ ∧
        Z ζ ∈ ball (0:ℂ) (r^2) ∧
        L (Z ζ) = ζ := by

    filter_upwards [
      hZa.eventually_analyticAt,
      hZev, hright]
      with ζ hA' hmem hEq'

    exact ⟨hA',hmem,hEq'⟩

  obtain ⟨s,hs,hsball⟩ :=
    Metric.eventually_nhds_iff_ball.mp himage

  exact ⟨hH0,hLa,hL0,hLd,hd0,
    Z,hZa,hZ0,hZd,
    r,hr,hchart,hphase,
    s,hs,hsball⟩

#print axioms analytic_inverse_at_zero
#print axioms physical_endpoint_chart

end

end Nuttall.DeficitI.PhysicalEndpointChart

