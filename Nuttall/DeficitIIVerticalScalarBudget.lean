import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set MeasureTheory
open scoped Interval

noncomputable section

set_option autoImplicit false

def verticalDenSq (u h y s : ℝ) : ℝ :=
  (u - h*s^2)^2 + (s*y)^2

def verticalKernel (u h y s : ℝ) : ℝ :=
  (u - h*s^2) / verticalDenSq u h y s

/-- No positive real-part assumption is needed
    for the denominator. -/
theorem verticalDenSq_pos
    {u h y s : ℝ}
    (hu : 0 < u) (hy : 0 < y) :
    0 < verticalDenSq u h y s := by
  by_cases hs : s = 0
  · subst s
    simp [verticalDenSq]
    positivity
  · have hsy : s*y ≠ 0 :=
      mul_ne_zero hs hy.ne'
    unfold verticalDenSq
    exact add_pos_of_nonneg_of_pos
      (sq_nonneg _)
      (sq_pos_of_ne_zero hsy)

/-- Exact cancellation in the real denominator
    on a vertical ray with a = u-h. -/
theorem verticalDenom_real_identity
    {a u h s : ℝ}
    (ha : a = u-h) :
    (1-s)*(u+h*s)+s*a =
      u*(1-s^2)+a*s^2 := by
  rw [ha]
  ring

/-- The negative contribution is bounded by
    |a|/y^2 over the entire interval. -/
theorem verticalKernel_global_lower
    {a u h y s : ℝ}
    (hu : 0 < u) (hy : 0 < y)
    (ha : a = u-h)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    -(|a|/y^2) ≤ verticalKernel u h y s := by

  have hs2 : s^2 ≤ 1 := by
    nlinarith only
      [mul_nonneg hs.1
        (sub_nonneg.mpr hs.2), hs.2]

  have hn : (-|a|) * s^2 ≤ u-h*s^2 := by
    have H :=
      mul_le_mul_of_nonneg_right
        (neg_abs_le a) (sq_nonneg s)
    have H' :=
      mul_nonneg hu.le (sub_nonneg.mpr hs2)
    calc
      (-|a|) * s^2 ≤ a * s^2 := H
      _ ≤ a * s^2 + u * (1 - s^2) := le_add_of_nonneg_right H'
      _ = u - h*s^2 := by rw [ha]; ring

  have hD : s^2*y^2 ≤
      verticalDenSq u h y s := by
    unfold verticalDenSq
    nlinarith only [sq_nonneg (u-h*s^2)]

  unfold verticalKernel
  apply (le_div_iff₀
    (verticalDenSq_pos hu hy)).2

  calc
    -(|a|/y^2)*verticalDenSq u h y s
        ≤ -(|a|/y^2)*(s^2*y^2) :=
      mul_le_mul_of_nonpos_left hD
        (neg_nonpos.mpr (by positivity))
    _ = (-|a|) * s^2 := by
      field_simp [hy.ne'] <;> ring
    _ ≤ u-h*s^2 := hn

/-- Uniform strictly positive part near s=0. -/
theorem verticalKernel_short_lower
    {u h y s : ℝ}
    (hu : 1/2 ≤ u) (hu' : u ≤ 2)
    (hh : 0 ≤ h) (hh' : h ≤ 2)
    (hy : 1 ≤ y)
    (hs : 0 ≤ s)
    (hshort : s ≤ 1/(2*(1+y))) :
    1/16 ≤ verticalKernel u h y s := by

  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := by linarith

  have hs4 : s ≤ 1/4 :=
    hshort.trans
      (one_div_le_one_div_of_le
        (by norm_num) (by linarith))

  have hs2 : s^2 ≤ (1/4 : ℝ)^2 :=
    (sq_le_sq₀ hs (by norm_num)).mpr hs4

  have hlo : 3/8 ≤ u-h*s^2 := by
    have H :=
      mul_le_mul_of_nonneg_right hh'
        (sq_nonneg s)
    nlinarith only [H, hs2, hu]

  have hhi : u-h*s^2 ≤ 2 := by
    nlinarith only
      [mul_nonneg hh (sq_nonneg s), hu']

  have hsy : s*y ≤ 1/2 := by
    have H :=
      (le_div_iff₀
        (show 0 < 2*(1+y) by positivity)).mp
        hshort
    nlinarith only [H, hs]

  have hA : (u-h*s^2)^2 ≤ (2 : ℝ)^2 :=
    (sq_le_sq₀
      (by linarith only [hlo])
      (by norm_num)).mpr hhi

  have hB : (s*y)^2 ≤ (1/2 : ℝ)^2 :=
    (sq_le_sq₀
      (mul_nonneg hs hy0.le)
      (by norm_num)).mpr hsy

  have hD : verticalDenSq u h y s ≤ 5 := by
    unfold verticalDenSq
    linarith only [hA, hB]

  unfold verticalKernel
  exact (le_div_iff₀
    (verticalDenSq_pos hu0 hy0)).2
    (by linarith only [hlo, hD])

/-- Integrating the signed kernel after adding
    its uniform negative-part budget. -/
theorem verticalKernel_integral_lower
    {a u h y : ℝ}
    (hu : 1/2 ≤ u) (hu' : u ≤ 2)
    (hh : 0 ≤ h) (hh' : h ≤ 2)
    (hy : 1 ≤ y)
    (ha : a = u-h) :
    1/(32*(1+y)) - |a|/y^2 ≤
      ∫ s in (0 : ℝ)..1,
        verticalKernel u h y s := by

  have hu0 : 0 < u := by linarith
  have hy0 : 0 < y := by linarith

  let F : ℝ → ℝ := verticalKernel u h y
  let c : ℝ := |a|/y^2
  let G : ℝ → ℝ := fun s => F s+c
  let s₀ : ℝ := 1/(2*(1+y))

  have hc : 0 ≤ c := by
    unfold c
    positivity

  have hs₀ : 0 < s₀ := by
    unfold s₀
    positivity

  have hs₁ : s₀ ≤ 1 := by
    unfold s₀
    apply (div_le_iff₀
      (show 0 < 2*(1+y) by positivity)).2
    linarith

  have hFc : ContinuousOn F (Icc 0 1) := by
    unfold F verticalKernel
    apply ContinuousOn.div
    · fun_prop
    · unfold verticalDenSq
      fun_prop
    · intro s hs
      exact (verticalDenSq_pos
        (s := s) hu0 hy0).ne'

  have hGc : ContinuousOn G (Icc 0 1) :=
    hFc.add continuousOn_const

  have hFi : IntervalIntegrable F volume 0 1 :=
    hFc.intervalIntegrable_of_Icc (by norm_num)

  have hGi : IntervalIntegrable G volume 0 1 :=
    hGc.intervalIntegrable_of_Icc (by norm_num)

  have hG₀ (s : ℝ) (hs : s ∈ Icc 0 1) :
      0 ≤ G s := by
    have H :=
      verticalKernel_global_lower hu0 hy0 ha hs
    dsimp [G, F, c]
    linarith only [H]

  have hGlo (s : ℝ) (hs : s ∈ Icc 0 s₀) :
      1/16 ≤ G s := by
    have H :=
      verticalKernel_short_lower hu hu' hh hh'
        hy hs.1 hs.2
    dsimp [G, F]
    linarith only [H, hc]

  have hIs : Icc (0 : ℝ) s₀ ⊆ Icc 0 1 :=
    Icc_subset_Icc le_rfl hs₁

  have hpart : s₀*(1/16) ≤
      ∫ s in (0 : ℝ)..s₀, G s := by
    have H :=
      intervalIntegral.integral_mono_on
        (μ := volume) hs₀.le
        (continuous_const.intervalIntegrable
          (0 : ℝ) s₀)
        ((hGc.mono hIs).intervalIntegrable_of_Icc
          hs₀.le)
        hGlo
    simpa [intervalIntegral.integral_const,
      smul_eq_mul] using H

  have hwhole : s₀*(1/16) ≤
      ∫ s in (0 : ℝ)..1, G s := by
    apply hpart.trans
      (intervalIntegral.integral_mono_interval
        le_rfl hs₀.le hs₁ ?_ hGi)
    filter_upwards
      [ae_restrict_mem (μ := volume)
        measurableSet_Ioc] with s hS
    exact hG₀ s (Ioc_subset_Icc_self hS)

  have hEq :
      (∫ s in (0 : ℝ)..1, G s) =
        (∫ s in (0 : ℝ)..1, F s)+c := by
    unfold G
    rw [intervalIntegral.integral_add hFi
      (continuous_const.intervalIntegrable
        (0 : ℝ) 1)]
    simp [intervalIntegral.integral_const,
      smul_eq_mul]

  have hscale : s₀*(1/16) = 1/(32*(1+y)) := by
    unfold s₀
    field_simp [show (1 : ℝ) + y ≠ 0 by linarith] <;> ring

  rw [hEq, hscale] at hwhole
  change _ ≤ ∫ s in (0 : ℝ)..1, F s
  change _ - c ≤ _
  linarith only [hwhole]

/-- Absorption of the complete signed error.
    This is the finite scalar budget for (5). -/
theorem vertical_phase_budget_absorb
    {a ε y m : ℝ}
    (he : 0 ≤ ε) (hemax : ε ≤ 1/100)
    (hy : 1 ≤ y)
    (ha : |a| ≤ 20*ε^3)
    (hm :
      ε/(32*(1+y)) -
        (2+ε)*(|a|/y^2) ≤ m) :
    ε/(64*(1+y)) ≤ m := by

  have hy0 : 0 < y := by linarith
  have hy2 : 0 < y^2 := by positivity
  have hy1 : 0 < 1+y := by positivity

  have hYY : 1+y ≤ 2*y^2 := by
    nlinarith only
      [mul_nonneg (sub_nonneg.mpr hy)
        (show 0 ≤ 2*y+1 by linarith)]

  have hA : |a|/y^2 ≤
      40*ε^3/(1+y) := by
    calc
      _ ≤ 20*ε^3/y^2 :=
        div_le_div_of_nonneg_right ha hy2.le
      _ ≤ _ := by
        apply (div_le_div_iff₀ hy2 hy1).2
        have H :=
          mul_le_mul_of_nonneg_left hYY
            (show 0 ≤ 20*ε^3 by positivity)
        nlinarith only [H]

  have hcost :
      (2+ε)*(|a|/y^2) ≤
        120*ε^3/(1+y) := by
    calc
      _ ≤ 3*(|a|/y^2) :=
        mul_le_mul_of_nonneg_right
          (by linarith only [hemax])
          (by positivity)
      _ ≤ 3*(40*ε^3/(1+y)) :=
        mul_le_mul_of_nonneg_left hA
          (by norm_num)
      _ = _ := by ring

  have he2 : ε^2 ≤ (1/100 : ℝ)^2 :=
    (sq_le_sq₀ he (by norm_num)).mpr hemax

  have hE : 120*ε^3 ≤ ε/64 := by
    have H := mul_le_mul_of_nonneg_right he2 he
    nlinarith only [H, he]

  have hC : 120*ε^3/(1+y) ≤
      ε/(64*(1+y)) := by
    calc
      _ ≤ (ε/64)/(1+y) :=
        div_le_div_of_nonneg_right hE hy1.le
      _ = _ := by field_simp [hy1.ne'] <;> ring

  have hEq : ε/(32*(1+y)) =
      2*(ε/(64*(1+y))) := by field_simp [hy1.ne'] <;> ring

  linarith only [hm, hcost, hC, hEq]

end
end Nuttall.DeficitII
