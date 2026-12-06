import Nuttall.FourierRoundedProduct

namespace Nuttall

/-- Multiply an integer-grid value by a rational and round down once.
The error allowance is one grid unit, irrespective of the sign. -/
theorem witnessGrid_ratio_round_error {d v a b : ℤ} (hd : 0 < d) (hb : 0 < b) :
    |((v*a/b:ℤ):ℝ)/(d:ℝ) - ((v:ℝ)/(d:ℝ))*((a:ℝ)/(b:ℝ))| ≤ 1/(d:ℝ) := by
  let n := v*a
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₀ : 0 ≤ ((n % b:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg n hb.ne'
  have h₁ : ((n % b:ℤ):ℝ) < (b:ℝ) := by exact_mod_cast Int.emod_lt_of_pos n hb
  have h₂ : ((n % b:ℤ):ℝ) + (b:ℝ)*((n / b:ℤ):ℝ) = (n:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv n b
  have h₃ : ((n / b:ℤ):ℝ)/(d:ℝ) - ((v:ℝ)/(d:ℝ))*((a:ℝ)/(b:ℝ)) =
      -((n % b:ℤ):ℝ)/((b:ℝ)*(d:ℝ)) := by
    have hc : (n:ℝ) = (v:ℝ)*(a:ℝ) := by simp [n]
    field_simp [hdR.ne', hbR.ne']
    linarith only [h₂,hc]
  change |((n / b:ℤ):ℝ)/(d:ℝ) - ((v:ℝ)/(d:ℝ))*((a:ℝ)/(b:ℝ))| ≤ _
  rw [h₃, neg_div, abs_neg, abs_of_nonneg (div_nonneg h₀ (by positivity))]
  apply (div_le_div_iff₀ (by positivity) hdR).2
  simpa only [one_mul, mul_one, mul_comm] using mul_le_mul_of_nonneg_right h₁.le hdR.le

#print axioms witnessGrid_ratio_round_error


/-- GMP's initial odd seed division truncates toward zero, rather than
rounding down. Its signed remainder gives the same one-unit bound. -/
theorem witnessGrid_ratio_trunc_error {d v a b : ℤ} (hd : 0 < d) (hb : 0 < b) :
    |(((v*a).tdiv b : ℤ):ℝ)/(d:ℝ) - ((v:ℝ)/(d:ℝ))*((a:ℝ)/(b:ℝ))| ≤ 1/(d:ℝ) := by
  let n := v*a
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hbN : 0 < b.natAbs := Int.natAbs_pos.mpr hb.ne'
  have hm : (n.tmod b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ hbN
  have hmR : |((n.tmod b : ℤ):ℝ)| ≤ (b:ℝ) := by
    have H : ((n.tmod b).natAbs:ℝ) ≤ (b.natAbs:ℝ) := by exact_mod_cast hm.le
    simpa only [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hbR.le] using H
  have hx : ((n.tmod b:ℤ):ℝ) + (b:ℝ)*((n.tdiv b:ℤ):ℝ) = (n:ℝ) := by
    exact_mod_cast Int.tmod_add_mul_tdiv n b
  have he : ((n.tdiv b:ℤ):ℝ)/(d:ℝ) - ((v:ℝ)/(d:ℝ))*((a:ℝ)/(b:ℝ)) =
      -((n.tmod b:ℤ):ℝ)/((b:ℝ)*(d:ℝ)) := by
    have hc : (n:ℝ) = (v:ℝ)*(a:ℝ) := by simp [n]
    field_simp [hdR.ne', hbR.ne']
    linarith only [hx,hc]
  change |((n.tdiv b:ℤ):ℝ)/(d:ℝ) - ((v:ℝ)/(d:ℝ))*((a:ℝ)/(b:ℝ))| ≤ _
  rw [he, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hbR.le hdR.le)]
  calc
    _ ≤ (b:ℝ)/((b:ℝ)*(d:ℝ)) := div_le_div_of_nonneg_right hmR (by positivity)
    _ = _ := by field_simp [hdR.ne', hbR.ne']

#print axioms witnessGrid_ratio_trunc_error

end Nuttall
