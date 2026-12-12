import Nuttall.DeficitIAnalyticEndpointChart

namespace Nuttall.DeficitI.EndpointMultiplier

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Interval Topology

noncomputable section

/-- Uniform denominator clearance at either
endpoint, including the limiting case Re A = 0. -/
theorem phaseDenom_endpoint_lower
    {u h d : ℝ} {A : ℂ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (ha : 0 ≤ A.re)
    (hdu : 2*d ≤ u)
    (hdb : 2*d ≤ |A.im|)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    d ≤ ‖phaseDenom u h A t‖ := by

  by_cases H : t ≤ 1/2

  · have hre :
        (phaseDenom u h A t).re =
          (1-t)*(u+h*t)+t*A.re := by
      simp [phaseDenom, Complex.mul_re]

    calc
      d ≤ (1/2 : ℝ)*u := by linarith
      _ ≤ (1-t)*u :=
        mul_le_mul_of_nonneg_right
          (by linarith) hu.le
      _ ≤ (1-t)*(u+h*t) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right
            (mul_nonneg hh ht.1))
          (sub_nonneg.mpr ht.2)
      _ ≤ (phaseDenom u h A t).re := by
        rw [hre]
        exact le_add_of_nonneg_right
          (mul_nonneg ht.1 ha)
      _ ≤ _ := Complex.re_le_norm _

  · have him :
        (phaseDenom u h A t).im = t*A.im := by
      simp [phaseDenom, Complex.mul_im]

    calc
      d ≤ (1/2 : ℝ)*|A.im| := by linarith
      _ ≤ t*|A.im| :=
        mul_le_mul_of_nonneg_right
          (by linarith) (abs_nonneg _)
      _ = |(phaseDenom u h A t).im| := by
        rw [him, abs_mul,
          abs_of_nonneg ht.1]
      _ ≤ _ := Complex.abs_im_le_norm _

/-- Clearance throughout a disk, obtained
from the exact affine dependence on ξ. -/
theorem phaseDenom_disk_lower
    {u h d : ℝ} {A ξ : ℂ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (ha : 0 ≤ A.re)
    (hdu : 2*d ≤ u)
    (hdb : 2*d ≤ |A.im|)
    (hξ : ‖ξ‖ < d/2)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    d/2 ≤ ‖phaseDenom u h (A+ξ) t‖ := by

  have hbase :=
    phaseDenom_endpoint_lower
      hu hh ha hdu hdb ht

  have heq :
      phaseDenom u h A t =
        phaseDenom u h (A+ξ) t-(t:ℂ)*ξ := by
    unfold phaseDenom
    ring

  have hsmall : ‖(t:ℂ)*ξ‖ ≤ ‖ξ‖ := by
    rw [norm_mul,
      Complex.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left
      (norm_nonneg _) ht.2

  have H := norm_sub_le
    (phaseDenom u h (A+ξ) t)
    ((t:ℂ)*ξ)

  rw [← heq] at H

  linarith

/-- Analyticity of the actual manuscript
multiplier at either endpoint.

The conclusion is expressed in the shifted
coordinate needed by endpointH. -/
theorem phaseM_hasDerivAt_eventually_endpoint
    {u h R ε : ℝ} {A : ℂ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (ha : 0 ≤ A.re)
    (hA : 0 < |A.im|) :
    ∀ᶠ ξ in 𝓝 (0:ℂ), HasDerivAt
      (fun x => phaseM u h R ε (A+x))
      (((2/R:ℝ):ℂ)*(-(1:ℂ)/(A+ξ)^2) +
        (ε:ℂ)*(∫ t in (0:ℝ)..1, -(t:ℂ)/(phaseDenom u h (A+ξ) t)^2)) ξ := by

  let d : ℝ := min u |A.im| / 2

  have hd : 0 < d := by
    dsimp [d]
    exact div_pos (lt_min hu hA)
      (by norm_num)

  have hdu : 2*d ≤ u := by
    dsimp [d]
    linarith [min_le_left u |A.im|]

  have hdb : 2*d ≤ |A.im| := by
    dsimp [d]
    linarith [min_le_right u |A.im|]

  let S := ball (0:ℂ) (d/2)

  have hgap (x : ℂ) (hx : x ∈ S)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      d/2 ≤ ‖phaseDenom u h (A+x) t‖ := by
    have hx' : ‖x‖ < d/2 := by
      simpa [S, mem_ball, dist_eq_norm]
        using hx

    exact phaseDenom_disk_lower
      hu hh ha hdu hdb hx' ht

  have hne (x : ℂ) (hx : x ∈ S)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      phaseDenom u h (A+x) t ≠ 0 := by
    intro H
    have hg := hgap x hx t ht
    rw [H, norm_zero] at hg
    linarith

  let F : ℂ → ℝ → ℂ :=
    fun x t =>
      (phaseDenom u h (A+x) t)⁻¹

  let D : ℂ → ℝ → ℂ :=
    fun x t =>
      -(t:ℂ)/(phaseDenom u h (A+x) t)^2

  have hFc (x : ℂ) (hx : x ∈ S) :
      ContinuousOn (F x) (Icc (0:ℝ) 1) := by
    have hc : ContinuousOn
        (fun t => phaseDenom u h (A+x) t)
        (Icc (0:ℝ) 1) := by
      unfold phaseDenom
      fun_prop

    exact hc.inv₀ (hne x hx)

  have hDc (x : ℂ) (hx : x ∈ S) :
      ContinuousOn (D x) (Icc (0:ℝ) 1) := by
    have hn : ContinuousOn
        (fun t : ℝ => -(t:ℂ))
        (Icc (0:ℝ) 1) := by fun_prop

    have hc : ContinuousOn
        (fun t => (phaseDenom u h (A+x) t)^2)
        (Icc (0:ℝ) 1) := by
      unfold phaseDenom
      fun_prop

    exact hn.div₀ hc
      (fun t ht => pow_ne_zero 2
        (hne x hx t ht))

  have hI : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le
      (by norm_num : (0:ℝ) ≤ 1)]
    exact Ioc_subset_Icc_self

  have hdiff :
      ∀ᵐ t ∂volume,
      t ∈ uIoc (0:ℝ) 1 →
      ∀ x ∈ S,
        HasDerivAt (fun y => F y t) (D x t) x := by

    refine ae_of_all _ ?_
    intro t ht x hx

    have hl : HasDerivAt
        (fun y : ℂ => A+y) 1 x :=
      (hasDerivAt_id' x).const_add A

    have hm := hl.const_mul (t:ℂ)
    rw [mul_one] at hm

    have hden : HasDerivAt
        (fun y : ℂ =>
          phaseDenom u h (A+y) t)
        (t:ℂ) x :=
      hm.const_add
        (((1-t)*(u+h*t) : ℝ) : ℂ)

    exact hden.inv (hne x hx t (hI ht))

  have hbound :
      ∀ᵐ t ∂volume,
      t ∈ uIoc (0:ℝ) 1 →
      ∀ x ∈ S,
        ‖D x t‖ ≤ 1/(d/2)^2 := by

    refine ae_of_all _ ?_
    intro t ht x hx

    have ht' := hI ht
    have hg := hgap x hx t ht'

    have hsquare :
        (d/2)^2 ≤
          ‖phaseDenom u h (A+x) t‖^2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hg hg
        (by positivity) (norm_nonneg _)

    dsimp [D]
    rw [norm_div, norm_neg, norm_pow,
      Complex.norm_of_nonneg ht'.1]

    calc
      _ ≤ 1/‖phaseDenom u h (A+x) t‖^2 :=
        div_le_div_of_nonneg_right
          ht'.2 (sq_nonneg _)
      _ ≤ _ :=
        one_div_le_one_div_of_le
          (by positivity) hsquare

  have hSn : S ∈ 𝓝 (0:ℂ) :=
    Metric.ball_mem_nhds _ (by positivity)

  filter_upwards [hSn] with x hx

  have hnb : S ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds hx

  have H :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D)
      (bound := fun _ => 1/(d/2)^2)
      hnb
      (by
        filter_upwards [hnb] with y hy
        exact ((hFc y hy).mono hI).aestronglyMeasurable measurableSet_uIoc)
      ((hFc x hx).intervalIntegrable_of_Icc
        (by norm_num))
      (((hDc x hx).mono hI).aestronglyMeasurable measurableSet_uIoc)
      hbound
      (continuous_const.intervalIntegrable 0 1)
      hdiff

  have hA0 : A+x ≠ 0 := by
    have HH := hne x hx 1
      (by norm_num : (1:ℝ) ∈ Icc 0 1)
    simpa [phaseDenom] using HH

  have hl : HasDerivAt
      (fun y : ℂ => A+y) 1 x :=
    (hasDerivAt_id' x).const_add A

  have h₁ := (hl.inv hA0).const_mul
    (((2/R : ℝ) : ℂ))

  have h₂ := H.2.const_mul (ε:ℂ)

  exact h₁.add h₂

theorem phaseM_analytic_at_endpoint
    {u h R ε : ℝ} {A : ℂ}
    (hu : 0 < u) (hh : 0 ≤ h) (ha : 0 ≤ A.re) (hA : 0 < |A.im|) :
    AnalyticAt ℂ (fun ξ => phaseM u h R ε (A+ξ)) 0 := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  exact (phaseM_hasDerivAt_eventually_endpoint (R:=R) (ε:=ε) hu hh ha hA).mono
    (fun _ h => h.differentiableAt)

#print axioms phaseDenom_endpoint_lower
#print axioms phaseDenom_disk_lower
#print axioms phaseM_analytic_at_endpoint
#print axioms phaseM_hasDerivAt_eventually_endpoint

end

end Nuttall.DeficitI.EndpointMultiplier

