import Mathlib.Analysis.Complex.JensenFormula

/-! A one-threshold Jensen budget for the §9 logarithmic perturbation. -/

namespace Nuttall.LimitTwo

open Complex Metric MeromorphicOn
open scoped BigOperators

noncomputable section

/-- A Jensen bound on the reciprocal disk, using radii 1/x and 2/x. -/
theorem jensen_reciprocal_disk {Q : ℂ → ℂ} {E K x : ℝ} (hx : 0 < x)
    (hE : 1 ≤ E) (hK : 0 ≤ K) (hQ : Q 0 = 1)
    (ha : AnalyticOnNhd ℂ Q (closedBall 0 (2 / x)))
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 / x), ‖Q w‖ ≤ E * Real.exp (K * ‖w‖)) :
    (↑(∑ᶠ u, divisor Q (closedBall 0 (1 / x)) u) : ℝ) ≤
      (Real.log E + 2 * K / x) / Real.log 2 := by
  have hr : 0 < (1 : ℝ) / x := by positivity
  have hR : 0 < (2 : ℝ) / x := by positivity
  have hM : 1 ≤ E * Real.exp (2 * K / x) := by
    have hh := Real.one_le_exp (show 0 ≤ 2 * K / x by positivity)
    nlinarith
  have hnorm (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (2 / x)) :
      ‖w‖ = 2 / x := by simpa [mem_sphere, dist_eq_norm] using hw
  have hb' (w : ℂ) (hw : w ∈ sphere (0 : ℂ) |2 / x|) :
      ‖Q w‖ ≤ E * Real.exp (2 * K / x) := by
    rw [abs_of_pos hR] at hw
    simpa only [hnorm w hw, show K * (2 / x) = 2 * K / x by ring] using hb w hw
  have hj := AnalyticOnNhd.sum_divisor_le (f := Q) (c := (0 : ℂ))
    (r := 1 / x) (R := 2 / x)
    (by rwa [abs_of_pos hr])
    (by rw [abs_of_pos hr, abs_of_pos hR]; exact div_lt_div_of_pos_right (by norm_num) hx)
    hM (by simpa only [abs_of_pos hR] using ha)
    (by simp [hQ]) hb'
  rw [abs_of_pos hr] at hj
  simpa only [abs_of_pos hr, hQ, norm_one, div_one,
    show (2 / x) / (1 / x) = 2 by field_simp,
    Real.log_mul (by linarith : E ≠ 0) (Real.exp_ne_zero _), Real.log_exp] using hj

/-- A single count above x controls the full sum of truncated root sizes.
Indices, rather than distinct values, ensure that multiplicities are retained. -/
theorem rootMass_le_threshold {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∑ i ∈ S, min 1 (‖ρ i‖ / a) ≤
      (S.card : ℝ) * (x / a) + ((S.filter fun i => x ≤ ‖ρ i‖).card : ℝ) := by
  classical
  calc
    _ ≤ ∑ i ∈ S, (x / a + if x ≤ ‖ρ i‖ then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with h
      · exact (min_le_left _ _).trans (by have := div_nonneg hx ha.le; linarith)
      · rw [add_zero]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (lt_of_not_ge h).le ha.le)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter]
      simp

/-- Combines the two estimates once the reciprocal divisor is identified
with the supplied list of nonzero roots, including their multiplicities. -/
theorem rootMass_le_jensen {ι : Type*} (S : Finset ι) (ρ : ι → ℂ)
    {Q : ℂ → ℂ} {E K a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hE : 1 ≤ E) (hK : 0 ≤ K) (hQ : Q 0 = 1)
    (hAn : AnalyticOnNhd ℂ Q (closedBall 0 (2 / x)))
    (hb : ∀ w ∈ sphere (0 : ℂ) (2 / x), ‖Q w‖ ≤ E * Real.exp (K * ‖w‖))
    (hCount : (((S.filter fun i => x ≤ ‖ρ i‖).card : ℕ) : ℝ) ≤
      (↑(∑ᶠ u, divisor Q (closedBall 0 (1 / x)) u) : ℝ)) :
    ∑ i ∈ S, min 1 (‖ρ i‖ / a) ≤
      (S.card : ℝ) * (x / a) + (Real.log E + 2 * K / x) / Real.log 2 :=
  (rootMass_le_threshold S ρ ha hx.le).trans (add_le_add_right
    (hCount.trans (jensen_reciprocal_disk hx hE hK hQ hAn hb)) _)

end

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.rootMass_le_jensen
