import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Nuttall

open Filter MeasureTheory Set
open scoped Interval BigOperators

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

/-- Lower bounds on the mean logarithms of the factors give a lower
bound on the integral of their product. Individual roots are allowed
in the interval since factor positivity is only required almost everywhere. -/
theorem integral_prod_lower_of_log_integrals {ι : Type*} [Fintype ι]
    {b : ℝ} (hb : 0 < b) (f : ι → ℝ → ℝ) (c : ι → ℝ)
    (hpos : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 b), 0 < f i x)
    (hf : IntegrableOn (fun x => ∏ i, f i x) (Ioc 0 b))
    (hlog : ∀ i, IntegrableOn (fun x => Real.log (f i x)) (Ioc 0 b))
    (hmean : ∀ i, b*c i ≤ ∫ x in Ioc 0 b, Real.log (f i x)) :
    b*Real.exp (∑ i, c i) ≤ ∫ x in Ioc 0 b, ∏ i, f i x := by
  classical
  let s := Ioc (0:ℝ) b
  let g (x : ℝ) := ∏ i, f i x
  have hpos' : ∀ᵐ x ∂volume.restrict s, ∀ i, 0 < f i x := ae_all_iff.mpr hpos
  have hgpos : ∀ᵐ x ∂volume.restrict s, 0 < g x :=
    hpos'.mono (fun _ hx => Finset.prod_pos (fun i _ => hx i))
  have hlog_eq : (fun x => Real.log (g x)) =ᵐ[volume.restrict s]
      (fun x => ∑ i, Real.log (f i x)) :=
    hpos'.mono (fun _ hx => Real.log_prod (fun i _ => (hx i).ne'))
  have hlog_int : IntegrableOn (fun x => Real.log (g x)) s :=
    (integrable_finsetSum Finset.univ (fun i _ => hlog i)).congr hlog_eq.symm
  have hs : volume s = ENNReal.ofReal b := by simp [s, Real.volume_Ioc]
  have hs₀ : volume s ≠ 0 := by rw [hs]; exact (ENNReal.ofReal_pos.mpr hb).ne'
  have hs_top : volume s ≠ ⊤ := by rw [hs]; exact ENNReal.ofReal_ne_top
  have hJ := exp_setAverage_log_le_setAverage hs₀ hs_top hgpos hf hlog_int
  have hs' : volume.real s = b := by
    rw [measureReal_def, hs, ENNReal.toReal_ofReal hb.le]
  rw [setAverage_eq, setAverage_eq, hs', smul_eq_mul, smul_eq_mul] at hJ
  have hsum : b*(∑ i, c i) ≤ ∫ x in s, Real.log (g x) := by
    rw [Finset.mul_sum, integral_congr_ae hlog_eq, integral_finsetSum _ (fun i _ => hlog i)]
    exact Finset.sum_le_sum (fun i _ => hmean i)
  have hmean' : (∑ i, c i) ≤ b⁻¹ * ∫ x in s, Real.log (g x) := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hb).2 (by simpa only [mul_comm] using hsum)
  calc
    _ ≤ b*(b⁻¹ * ∫ x in s, g x) :=
      mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 hmean').trans hJ) hb.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

/-- A positive scale adds its logarithm to the clipped-distance
average. The identity holds almost everywhere even at a real root. -/
theorem log_scaled_clipped_distance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    IntegrableOn (fun x => Real.log (a*min |x-z| b)) (Ioc 0 b) ∧
      b*(Real.log a+Real.log (b/2)-1) ≤
        ∫ x in Ioc 0 b, Real.log (a*min |x-z| b) := by
  let s := Ioc (0:ℝ) b
  have hlog := (intervalIntegrable_log_clipped_distance hb z).1
  have hconst := (intervalIntegrable_const
    (c := Real.log a) (μ := volume) (a := 0) (b := b)).1
  have heq : (fun x => Real.log (a*min |x-z| b)) =ᵐ[volume.restrict s]
      (fun x => Real.log a+Real.log (min |x-z| b)) := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := s)) (volume.ae_ne z)] with x hx
    exact Real.log_mul ha.ne' (lt_min (abs_pos.mpr (sub_ne_zero.mpr hx)) hb).ne'
  refine ⟨(hconst.add hlog).congr heq.symm, ?_⟩
  change _ ≤ ∫ x in s, Real.log (a*min |x-z| b)
  rw [integral_congr_ae heq, integral_add hconst hlog, setIntegral_const,
    smul_eq_mul, Real.volume_real_Ioc_of_le hb.le, sub_zero]
  have h := integral_log_clipped_distance_lower hb z
  rw [intervalIntegral.integral_of_le hb.le] at h
  linarith only [h]

#print axioms integral_log_clipped_distance_lower
#print axioms integral_prod_lower_of_log_integrals
#print axioms log_scaled_clipped_distance

end Nuttall
