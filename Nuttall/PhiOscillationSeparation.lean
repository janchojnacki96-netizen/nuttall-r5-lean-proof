import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Nuttall

/-- For positive indices, the logarithmic spacing is bounded below by
twice the relative gap measured against the larger index. -/
private theorem twice_sub_div_le_twice_log_div {n j : ℕ} (hn : 0 < n) (hnj : n ≤ j) :
    2*((j:ℝ)-n)/(j:ℝ) ≤ 2*Real.log ((j:ℝ)/(n:ℝ)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : (0:ℝ) < j := by exact_mod_cast hn.trans_le hnj
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hj' hn')
  rw [inv_div] at h
  rw [mul_div_assoc, sub_div, div_self hj'.ne']
  linarith

/-- The intervals of half-width h/n around c−2 log n are strictly
ordered for indices above the explicit spacing threshold. -/
theorem phiOscillationBands_separated {c h : ℝ} {n j : ℕ}
    (hn : 0 < n) (hnj : n < j) (hh : h*(2*(n:ℝ)+1) < 2*(n:ℝ)) :
    c-2*Real.log (j:ℝ)+h/(j:ℝ) < c-2*Real.log (n:ℝ)-h/(n:ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : (0:ℝ) < j := by exact_mod_cast hn.trans hnj
  have hgap : (1:ℝ) ≤ (j:ℝ)-n := by
    have H : (n:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hnj
    linarith only [H]
  have hle : h ≤ 2*(n:ℝ) := by
    by_contra! H
    have hprod := mul_lt_mul_of_pos_right H (show (0:ℝ) < 2*(n:ℝ)+1 by positivity)
    nlinarith [sq_nonneg (n:ℝ)]
  have hstep := mul_le_mul_of_nonneg_right hle (show 0 ≤ (j:ℝ)-n-1 by linarith)
  have hsum : h*(n:ℝ)+h*(j:ℝ) < 2*((j:ℝ)-n)*(n:ℝ) := by
    nlinarith only [hh, hstep]
  have hdiv : h/(j:ℝ)+h/(n:ℝ) < 2*((j:ℝ)-n)/(j:ℝ) := by
    apply (lt_div_iff₀ hj').2
    have he : (h/(j:ℝ)+h/(n:ℝ))*(j:ℝ) =
        (h*(n:ℝ)+h*(j:ℝ))/(n:ℝ) := by
      field_simp
    rw [he]
    exact (div_lt_iff₀ hn').2 hsum
  have hlog := hdiv.trans_le (twice_sub_div_le_twice_log_div hn hnj.le)
  rw [Real.log_div hj'.ne' hn'.ne'] at hlog
  linarith only [hlog]

/-- On the n-th band, every competing index has a saddle parameter
at absolute distance at least 2/(n+1)−h/n from zero. -/
theorem phiOscillation_competitor_parameter_abs_ge {h x : ℝ} {n j : ℕ}
    (hn : 0 < n) (hj : 0 < j) (hne : j ≠ n) (hx : |x| ≤ h/(n:ℝ)) :
    2/((n:ℝ)+1)-h/(n:ℝ) ≤ |x+2*Real.log ((j:ℝ)/(n:ℝ))| := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hbase : 2/((n:ℝ)+1) ≤ 2*Real.log (((n:ℝ)+1)/(n:ℝ)) := by
    have H := twice_sub_div_le_twice_log_div hn (Nat.le_succ n)
    simpa only [Nat.cast_succ, add_sub_cancel_left, mul_one] using H
  have hsep : 2/((n:ℝ)+1) ≤ |2*Real.log ((j:ℝ)/(n:ℝ))| := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hratio : ((n:ℝ)+1)/(n:ℝ) ≤ (n:ℝ)/(j:ℝ) := by
        apply (div_le_div_iff₀ hn' hj').2
        have hsub : (j:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [mul_le_mul_of_nonneg_right hsub (show 0 ≤ (n:ℝ)+1 by positivity)]
      have hlog := Real.log_le_log (by positivity : 0 < ((n:ℝ)+1)/(n:ℝ)) hratio
      rw [Real.log_div hn'.ne' hj'.ne'] at hlog
      apply hbase.trans
      rw [Real.log_div hj'.ne' hn'.ne']
      exact (show 2*Real.log (((n:ℝ)+1)/(n:ℝ)) ≤
        -(2*(Real.log (j:ℝ)-Real.log (n:ℝ))) by linarith only [hlog]).trans (neg_le_abs _)
    · have hratio : ((n:ℝ)+1)/(n:ℝ) ≤ (j:ℝ)/(n:ℝ) := by
        apply div_le_div_of_nonneg_right _ hn'.le
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hlog := Real.log_le_log (by positivity : 0 < ((n:ℝ)+1)/(n:ℝ)) hratio
      exact (hbase.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))).trans (le_abs_self _)
  have htri := abs_sub (x+2*Real.log ((j:ℝ)/(n:ℝ))) x
  rw [add_sub_cancel_left] at htri
  linarith only [htri, hsep, hx]

#print axioms phiOscillationBands_separated
#print axioms phiOscillation_competitor_parameter_abs_ge

end Nuttall
