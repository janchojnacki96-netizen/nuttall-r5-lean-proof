import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Nuttall

open Filter MeasureTheory Set
open scoped Interval

private theorem intervalIntegrable_log_sub (a b z : ℝ) :
    IntervalIntegrable (fun x => Real.log (x-z)) volume a b := by
  simpa only [sub_add_cancel] using
    (intervalIntegral.intervalIntegrable_log' (a := a-z) (b := b-z)).comp_sub_right z

private theorem integral_log_sub_of_mem {b z : ℝ} (hz : 0 ≤ z) (hzb : z ≤ b) :
    b*(Real.log (b/2)-1) ≤ ∫ x in (0:ℝ)..b, Real.log (x-z) := by
  have h := Real.convexOn_mul_log.2
    (show z ∈ Ici (0:ℝ) from hz) (show b-z ∈ Ici (0:ℝ) from sub_nonneg.mpr hzb)
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ)+1/2 = 1 by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*z+1/2*(b-z) = b/2 by ring] at h
  rw [intervalIntegral.integral_comp_sub_right, integral_log, zero_sub, Real.log_neg_eq_log]
  linarith only [h]

private theorem abs_sub_clamp_le {b : ℝ} (hb : 0 ≤ b) {x : ℝ} (hx : x ∈ Icc 0 b)
    (z : ℝ) : |x-max 0 (min z b)| ≤ |x-z| := by
  by_cases hz₀ : z ≤ 0
  · rw [max_eq_left ((min_le_left z b).trans hz₀), sub_zero, abs_of_nonneg hx.1,
      abs_of_nonneg (by linarith [hx.1] : 0 ≤ x-z)]
    linarith
  by_cases hbz : b ≤ z
  · rw [min_eq_right hbz, max_eq_right hb, abs_of_nonpos (sub_nonpos.mpr hx.2),
      abs_of_nonpos (sub_nonpos.mpr (hx.2.trans hbz))]
    linarith
  · rw [min_eq_left (le_of_not_ge hbz), max_eq_right (le_of_not_ge hz₀)]

/-- The integral of the log distance to any real point is bounded below
by that of the midpoint. This includes roots on the integration interval. -/
theorem integral_log_distance_lower {b : ℝ} (hb : 0 ≤ b) (z : ℝ) :
    b*(Real.log (b/2)-1) ≤ ∫ x in (0:ℝ)..b, Real.log (x-z) := by
  let y := max 0 (min z b)
  have hy₀ : 0 ≤ y := le_max_left _ _
  have hyb : y ≤ b := max_le hb (min_le_right _ _)
  apply (integral_log_sub_of_mem hy₀ hyb).trans
  apply intervalIntegral.integral_mono_ae_restrict hb
    (intervalIntegrable_log_sub 0 b y) (intervalIntegrable_log_sub 0 b z)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (ae_mono (Measure.restrict_le_self (s := Icc (0:ℝ) b)) (volume.ae_ne y))] with x hx hxy
  rw [← Real.log_abs (x-y), ← Real.log_abs (x-z)]
  exact Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hxy)) (abs_sub_clamp_le hb hx z)

theorem intervalIntegrable_log_clipped_distance {b : ℝ} (hb : 0 < b) (z : ℝ) :
    IntervalIntegrable (fun x => Real.log (min |x-z| b)) volume 0 b := by
  have h := (intervalIntegrable_log_sub 0 b z).def'
  have hc := (intervalIntegrable_const (c := Real.log b) (μ := volume) (a := 0) (b := b)).def'
  rw [intervalIntegrable_iff]
  refine (h.inf hc).congr ?_
  filter_upwards [ae_mono (Measure.restrict_le_self (s := uIoc (0:ℝ) b)) (volume.ae_ne z)]
    with x hx
  change min (Real.log (x-z)) (Real.log b) = Real.log (min |x-z| b)
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [← Real.log_abs (x-z)]
  rcases le_total |x-z| b with hle | hge
  · rw [min_eq_left hle, min_eq_left (Real.log_le_log hpos hle)]
  · rw [min_eq_right hge, min_eq_right (Real.log_le_log hb hge)]

/-- Capping a distance at the length of the interval preserves the
same midpoint lower bound for its logarithmic integral. -/
theorem integral_log_clipped_distance_lower {b : ℝ} (hb : 0 < b) (z : ℝ) :
    b*(Real.log (b/2)-1) ≤ ∫ x in (0:ℝ)..b, Real.log (min |x-z| b) := by
  let y := max 0 (min z b)
  have hy₀ : 0 ≤ y := le_max_left _ _
  have hyb : y ≤ b := max_le hb.le (min_le_right _ _)
  apply (integral_log_sub_of_mem hy₀ hyb).trans
  apply intervalIntegral.integral_mono_ae_restrict hb.le
    (intervalIntegrable_log_sub 0 b y) (intervalIntegrable_log_clipped_distance hb z)
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (ae_mono (Measure.restrict_le_self (s := Icc (0:ℝ) b)) (volume.ae_ne y))] with x hx hxy
  have hdist : |x-y| ≤ b := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← Real.log_abs (x-y)]
  exact Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hxy))
    (le_min (abs_sub_clamp_le hb.le hx z) hdist)

/-- Jensen's inequality for the logarithm of a positive slice density.
The positivity hypothesis is almost everywhere, allowing isolated
zeros from roots and Vandermonde factors. -/
theorem exp_setAverage_log_le_setAverage {s : Set ℝ} {f : ℝ → ℝ}
    (hs₀ : volume s ≠ 0) (hs_top : volume s ≠ ⊤)
    (hpos : ∀ᵐ x ∂volume.restrict s, 0 < f x)
    (hf : IntegrableOn f s) (hlog : IntegrableOn (fun x => Real.log (f x)) s) :
    Real.exp (⨍ x in s, Real.log (f x)) ≤ ⨍ x in s, f x := by
  have hexp : (fun x => Real.exp (Real.log (f x))) =ᵐ[volume.restrict s] f :=
    hpos.mono fun _ hx => Real.exp_log hx
  have h := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    hs₀ hs_top (Eventually.of_forall (fun _ => mem_univ _)) hlog (hf.congr hexp.symm)
  exact h.trans_eq (average_congr hexp)

#print axioms integral_log_clipped_distance_lower
#print axioms exp_setAverage_log_le_setAverage

end Nuttall
