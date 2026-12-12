import Nuttall.DeficitIEndpointChart
import Nuttall.DeficitIPhaseGraphSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Nuttall.DeficitI.AnalyticEndpointChart

open Complex Set Filter MeasureTheory Metric
open scoped Interval Topology

noncomputable section

/-- Radial coefficient after removing the
square-root singularity by ξ = v². -/
def radialJ (H : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  2 * ∫ t in (0:ℝ)..1,
    (t : ℂ)^2 * H ((t : ℂ)^2 * ξ)

theorem radialJ_zero (H : ℂ → ℂ) :
    radialJ H 0 = (2/3 : ℂ)*H 0 := by
  have hi : IntervalIntegrable
      (fun t : ℝ => t^2) volume 0 1 :=
    (continuous_id.pow 2).intervalIntegrable 0 1

  have hr :
      (∫ t in (0:ℝ)..1, t^2) = 1/3 := by
    rw [integral_pow]
    norm_num

  have hp :
      (∫ t in (0:ℝ)..1, (t : ℂ)^2) =
        (1/3 : ℂ) := by
    have H' :=
      Complex.ofRealCLM.intervalIntegral_comp_comm hi
    simpa [hr] using H'

  unfold radialJ
  simp only [mul_zero]
  rw [intervalIntegral.integral_mul_const, hp]
  ring

/-- Analyticity of the radial coefficient,
derived from analyticity of H. -/
theorem radialJ_hasDerivAt_eventually
    {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (radialJ H)
      (2 * ∫ t in (0:ℝ)..1, (t:ℂ)^2 * (deriv H ((t:ℂ)^2*z)*(t:ℂ)^2)) z := by

  obtain ⟨r, hr, hA⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      hH.eventually_analyticAt

  have hAn : AnalyticOnNhd ℂ H
      (ball (0:ℂ) r) := hA

  let ρ := r/2

  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity

  have hs : closedBall (0:ℂ) ρ ⊆
      ball (0:ℂ) r := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    dsimp [ρ] at hz
    linarith

  have hdc : ContinuousOn
      (fun z => ‖deriv H z‖)
      (closedBall (0:ℂ) ρ) :=
    (hAn.deriv.continuousOn.mono hs).norm

  obtain ⟨p, hp, hmax⟩ :=
    (isCompact_closedBall (0:ℂ) ρ).exists_isMaxOn
        ⟨0, by simp [hρ.le]⟩ hdc

  let C := ‖deriv H p‖

  have hC : 0 ≤ C := norm_nonneg _

  have hk (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      ‖(t : ℂ)^2‖ ≤ 1 := by
    rw [norm_pow,
      Complex.norm_of_nonneg ht.1]
    nlinarith [mul_nonneg ht.1
      (sub_nonneg.mpr ht.2)]

  have hscale (z : ℂ)
      (hz : z ∈ ball (0:ℂ) ρ)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (t : ℂ)^2*z ∈ closedBall (0:ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, sub_zero] at hz
    rw [mem_closedBall, dist_eq_norm,
      sub_zero, norm_mul]
    exact (mul_le_of_le_one_left
      (norm_nonneg z) (hk t ht)).trans hz.le

  let F : ℂ → ℝ → ℂ :=
    fun z t => (t : ℂ)^2 *
      H ((t : ℂ)^2*z)

  let D : ℂ → ℝ → ℂ :=
    fun z t => (t : ℂ)^2 *
      (deriv H ((t : ℂ)^2*z)*(t : ℂ)^2)

  have hFc (z : ℂ)
      (hz : z ∈ ball (0:ℂ) ρ) :
      ContinuousOn (F z) (Icc (0:ℝ) 1) := by
    have hg : ContinuousOn
        (fun t : ℝ => (t : ℂ)^2*z)
        (Icc (0:ℝ) 1) := by fun_prop
    have hcomp := hAn.continuousOn.comp hg
      (fun t ht => hs (hscale z hz t ht))
    exact
      (show ContinuousOn
        (fun t : ℝ => (t : ℂ)^2)
        (Icc (0:ℝ) 1) by fun_prop).mul hcomp

  have hDc (z : ℂ)
      (hz : z ∈ ball (0:ℂ) ρ) :
      ContinuousOn (D z) (Icc (0:ℝ) 1) := by
    have hg : ContinuousOn
        (fun t : ℝ => (t : ℂ)^2*z)
        (Icc (0:ℝ) 1) := by fun_prop
    have hcomp := hAn.deriv.continuousOn.comp hg
      (fun t ht => hs (hscale z hz t ht))
    have ht : ContinuousOn
        (fun t : ℝ => (t : ℂ)^2)
        (Icc (0:ℝ) 1) := by fun_prop
    exact ht.mul (hcomp.mul ht)

  have hI : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self

  filter_upwards [
    Metric.ball_mem_nhds (0:ℂ) hρ] with z hz

  have hnb := Metric.isOpen_ball.mem_nhds hz

  have hdiff :
      ∀ᵐ t ∂volume,
      t ∈ uIoc (0:ℝ) 1 →
      ∀ x ∈ ball (0:ℂ) ρ,
        HasDerivAt (fun y => F y t) (D x t) x := by
    refine ae_of_all _ ?_
    intro t ht x hx

    let k : ℂ := (t : ℂ)^2

    have hl : HasDerivAt
        (fun y : ℂ => k*y) k x := by
      simpa using
        (hasDerivAt_id x).const_mul k

    have h := (hAn (k*x)
      (hs (hscale x hx t (hI ht)))).differentiableAt.hasDerivAt

    exact (h.comp x hl).const_mul k

  have hbound :
      ∀ᵐ t ∂volume,
      t ∈ uIoc (0:ℝ) 1 →
      ∀ x ∈ ball (0:ℂ) ρ,
        ‖D x t‖ ≤ C := by
    refine ae_of_all _ ?_
    intro t ht x hx

    have hder :
        ‖deriv H ((t : ℂ)^2*x)‖ ≤ C :=
      isMaxOn_iff.mp hmax _
        (hscale x hx t (hI ht))

    have ht' := hk t (hI ht)

    dsimp [D]
    rw [norm_mul, norm_mul]

    calc
      _ ≤ 1*(C*1) :=
        mul_le_mul ht'
          (mul_le_mul hder ht'
            (norm_nonneg _) hC)
          (mul_nonneg (norm_nonneg _)
            (norm_nonneg _))
          (by norm_num)
      _ = C := by ring

  have Hder :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D)
      (bound := fun _ => C)
      hnb
      (by
        filter_upwards [hnb] with x hx
        exact ((hFc x hx).mono hI).aestronglyMeasurable measurableSet_uIoc)
      ((hFc z hz).intervalIntegrable_of_Icc
        (by norm_num))
      (((hDc z hz).mono hI).aestronglyMeasurable measurableSet_uIoc)
      hbound
      (continuous_const.intervalIntegrable 0 1)
      hdiff

  exact Hder.2.const_mul (2:ℂ)

theorem radialJ_analytic
    {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0) :
    AnalyticAt ℂ (radialJ H) 0 := by
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((radialJ_hasDerivAt_eventually hH).mono (fun _ hz => hz.differentiableAt))

theorem radialJ_hasDerivAt_zero
    {H : ℂ → ℂ}
    (hH : AnalyticAt ℂ H 0) :
    HasDerivAt (radialJ H) ((2/5:ℂ)*deriv H 0) 0 := by
  have h := Filter.Eventually.self_of_nhds (radialJ_hasDerivAt_eventually hH)
  have hi : IntervalIntegrable (fun t : ℝ => t^4) volume 0 1 :=
    (continuous_id.pow 4).intervalIntegrable 0 1
  have hr : (∫ t in (0:ℝ)..1, t^4) = 1/5 := by rw [integral_pow]; norm_num
  have hC : (∫ t in (0:ℝ)..1, (t:ℂ)^4) = (1/5:ℂ) := by
    simpa [hr] using Complex.ofRealCLM.intervalIntegral_comp_comm hi
  have hEq : (2 * ∫ t in (0:ℝ)..1, (t:ℂ)^2 *
      (deriv H ((t:ℂ)^2*0)*(t:ℂ)^2)) = (2/5:ℂ)*deriv H 0 := by
    simp only [mul_zero]
    have hV (t : ℝ) : (t:ℂ)^2*(deriv H 0*(t:ℂ)^2) = (t:ℂ)^4*deriv H 0 := by ring
    simp_rw [hV]
    rw [intervalIntegral.integral_mul_const,hC]
    ring
  rwa [hEq] at h

private theorem analytic_log_at
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [
    Complex.isOpen_slitPlane.mem_nhds hz]
    with x hx
  exact Complex.differentiableAt_log hx

/-- Normalized local square root.
B₀ selects the sheet, not the global log. -/
def rootFactor (c B₀ ξ : ℂ) : ℂ :=
  B₀ * Complex.exp
    (Complex.log (1+ξ/c)/2)

theorem rootFactor_zero (c B₀ : ℂ) :
    rootFactor c B₀ 0 = B₀ := by
  simp [rootFactor]

theorem rootFactor_square
    {c B₀ ξ : ℂ}
    (hc : c ≠ 0)
    (hB : B₀^2 = c)
    (hξ : 1+ξ/c ≠ 0) :
    rootFactor c B₀ ξ ^ 2 = c+ξ := by
  unfold rootFactor
  rw [mul_pow, hB,
    ← Complex.exp_nat_mul _ 2,
    show ((2:ℕ):ℂ)*
      (Complex.log (1+ξ/c)/2) =
        Complex.log (1+ξ/c) by ring,
    Complex.exp_log hξ]
  field_simp [hc] <;> ring

def endpointH (c B₀ : ℂ)
    (m : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  rootFactor c B₀ ξ * m ξ

theorem endpointH_analytic
    {c B₀ : ℂ} {m : ℂ → ℂ}
    (hm : AnalyticAt ℂ m 0) :
    AnalyticAt ℂ (endpointH c B₀ m) 0 := by

  have hl : AnalyticAt ℂ
      (fun ξ : ℂ => 1+ξ/c) 0 := by fun_prop

  have hlog : AnalyticAt ℂ
      (fun ξ : ℂ => Complex.log (1+ξ/c)) 0 := by
    have hlog0 : AnalyticAt ℂ Complex.log ((fun ξ : ℂ => 1+ξ/c) 0) :=
      analytic_log_at (by simp)
    exact hlog0.comp (f := fun ξ : ℂ => 1+ξ/c) hl

  have he : AnalyticAt ℂ
      (fun ξ : ℂ =>
        Complex.exp
          (Complex.log (1+ξ/c)/2)) 0 :=
    analyticAt_cexp.comp hlog.div_const

  have hB : AnalyticAt ℂ
      (rootFactor c B₀) 0 :=
    analyticAt_const.mul he

  exact hB.mul hm

def chartQ (H : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  (3/4 : ℂ)*radialJ H ξ

theorem chartQ_zero (H : ℂ → ℂ) :
    chartQ H 0 = H 0/2 := by
  rw [chartQ, radialJ_zero]
  ring

def chartScale (H : ℂ → ℂ)
    (κ ξ : ℂ) : ℂ :=
  Complex.exp
    ((Complex.log (chartQ H ξ)-κ)/3)

def chartL (H : ℂ → ℂ)
    (κ ξ : ℂ) : ℂ :=
  ξ*(chartScale H κ ξ)^2

def coverL (H : ℂ → ℂ)
    (κ v : ℂ) : ℂ :=
  v*chartScale H κ (v^2)

def liftedPhase (H : ℂ → ℂ)
    (v : ℂ) : ℂ :=
  v^3*radialJ H (v^2)

theorem coverL_square
    (H : ℂ → ℂ) (κ v : ℂ) :
    coverL H κ v ^ 2 =
      chartL H κ (v^2) := by
  simp [coverL, chartL, mul_pow]

/-- Exact cubic identity on the double cover.
κ = ±πi gives exp(-κ) = -1. -/
theorem coverL_cube
    {H : ℂ → ℂ} {κ v : ℂ}
    (hκ : Complex.exp (-κ) = -1)
    (hQ : chartQ H (v^2) ≠ 0) :
    coverL H κ v ^ 3 =
      -(3/4 : ℂ)*liftedPhase H v := by
  unfold coverL chartScale liftedPhase
  rw [mul_pow, ← Complex.exp_nat_mul _ 3,
    show ((3:ℕ):ℂ)*
      ((Complex.log (chartQ H (v^2))-κ)/3) =
        Complex.log (chartQ H (v^2))+(-κ)
      by ring,
    Complex.exp_add, Complex.exp_log hQ, hκ]
  unfold chartQ
  ring

/-- The actual local analytic chart.
Its simple zero is proved, not assumed. -/
theorem endpoint_chart_local
    {H : ℂ → ℂ} (κ : ℂ)
    (hH : AnalyticAt ℂ H 0)
    (h₀ : 0 < (H 0).re) :
    AnalyticAt ℂ (chartL H κ) 0 ∧
    chartL H κ 0 = 0 ∧
    HasDerivAt (chartL H κ)
      ((chartScale H κ 0)^2) 0 ∧
    (chartScale H κ 0)^2 ≠ 0 := by

  have hQ : AnalyticAt ℂ (chartQ H) 0 :=
    analyticAt_const.mul (radialJ_analytic hH)

  have hQr : 0 < (chartQ H 0).re := by
    rw [chartQ_zero,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re]
    positivity

  have hlog : AnalyticAt ℂ
      (fun ξ => Complex.log (chartQ H ξ)) 0 :=
    (analytic_log_at
      (Complex.mem_slitPlane_iff.mpr
        (Or.inl hQr))).comp hQ

  have ha : AnalyticAt ℂ
      (fun ξ =>
        (Complex.log (chartQ H ξ)-κ)/3) 0 :=
    (hlog.sub analyticAt_const).div_const

  have he : AnalyticAt ℂ
      (chartScale H κ) 0 :=
    analyticAt_cexp.comp ha

  have he₂ : AnalyticAt ℂ
      (fun ξ => (chartScale H κ ξ)^2) 0 := by
    exact he.pow 2

  have hl : AnalyticAt ℂ
      (chartL H κ) 0 :=
    analyticAt_id.mul he₂

  have hd : HasDerivAt (chartL H κ)
      ((chartScale H κ 0)^2) 0 := by
    change HasDerivAt (fun ξ : ℂ => ξ * (chartScale H κ ξ)^2) _ 0
    simpa only [id_eq, Pi.mul_def, one_mul, zero_mul, add_zero, mul_zero] using
      (hasDerivAt_id (0:ℂ)).mul
        he₂.differentiableAt.hasDerivAt

  exact ⟨hl, by simp [chartL], hd,
    pow_ne_zero _ (Complex.exp_ne_zero _)⟩

/-- Adapter from the normalized endpoint
root and the shifted analytic multiplier. -/
theorem endpoint_chart_of_multiplier
    {c B₀ κ : ℂ} {m : ℂ → ℂ}
    (hm : AnalyticAt ℂ m 0)
    (h₀ : 0 < (B₀*m 0).re) :
    let H := endpointH c B₀ m
    AnalyticAt ℂ (chartL H κ) 0 ∧
    chartL H κ 0 = 0 ∧
    HasDerivAt (chartL H κ)
      ((chartScale H κ 0)^2) 0 ∧
    (chartScale H κ 0)^2 ≠ 0 := by
  intro H
  apply endpoint_chart_local κ
    (endpointH_analytic hm)
  simpa [H, endpointH, rootFactor_zero]
    using h₀

#print axioms radialJ_analytic
#print axioms radialJ_hasDerivAt_eventually
#print axioms radialJ_hasDerivAt_zero
#print axioms radialJ_zero
#print axioms rootFactor_square
#print axioms endpointH_analytic
#print axioms coverL_square
#print axioms coverL_cube
#print axioms endpoint_chart_local
#print axioms endpoint_chart_of_multiplier

end

end Nuttall.DeficitI.AnalyticEndpointChart

