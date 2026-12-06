import Nuttall.PointWitnessNegativeJetTail
import Nuttall.PhiJetSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Nuttall

open scoped BigOperators

/-- Truncating a signed, scaled derivative at a nonnegative witness point.
No parity at the evaluation point is needed: the sign is applied to both
the exact value and the retained theta sum. -/
theorem abs_witness_negativeJet_truncation
    {P k N : ℕ} {t : ℝ} (hP : 1024 ≤ P) (hk : k ≤ 299)
    (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hcut : 16*((P:ℝ)+100) ≤ (N:ℝ)^2*Real.pi*Real.exp (4*t)) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi t) -
      (-1:ℝ)^k * (∑ n ∈ Finset.range N,
        auxiliaryWeightedSummand (phiJetPolynomial k) n t / (256:ℝ)^(k+1))| ≤
      (2:ℝ)^(-(P:ℤ)) := by
  let f (n : ℕ) := auxiliaryWeightedSummand (phiJetPolynomial k) n t / (256:ℝ)^(k+1)
  have hs : Summable f :=
    (auxiliaryWeightedSummand_summable (phiJetPolynomial k) t).div_const _
  have htail : |∑' j, f (j+N)| ≤ (2:ℝ)^(-(P:ℤ)) := by
    simpa only [Real.norm_eq_abs, f, add_comm N] using
      norm_witness_negativeJet_tail_le hP hk ht ht' hcut
  have hscale : (256:ℝ)^(-1-(k:ℤ)) = ((256:ℝ)^(k+1))⁻¹ := by
    rw [show -1-(k:ℤ) = -((k+1:ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hscale, iteratedDeriv_phi_eq_tsum]
  have hdiv : ((256:ℝ)^(k+1))⁻¹ * (∑' j, auxiliaryWeightedSummand (phiJetPolynomial k) j t)
      = ∑' j, f j := by simp [f,div_eq_mul_inv,tsum_mul_right,mul_comm]
  have H : ((256:ℝ)^(k+1))⁻¹ *
      ((-1:ℝ)^k * (∑' j, auxiliaryWeightedSummand (phiJetPolynomial k) j t)) =
      (-1:ℝ)^k * ∑' j, f j := by rw [← hdiv]; ring
  rw [H, ← mul_sub, ← hs.sum_add_tsum_nat_add N]
  change |(-1:ℝ)^k * ((∑ n ∈ Finset.range N, f n)+(∑' j, f (j+N)) -
    (∑ n ∈ Finset.range N, f n))| ≤ _
  rw [add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact htail

/-- A common cutoff sufficient for all 232 negative-index entries in the
rank-500 witness; the retained sums still require interval validation. -/
theorem rank500_negativeJet_tail_cutoff (k : ℕ) (hk : k ≤ 231) :
    |(256:ℝ)^(-1-(k:ℤ)) * ((-1:ℝ)^k * iteratedDeriv k W5.Phi (15/8192)) -
      (-1:ℝ)^k * (∑ n ∈ Finset.range 221,
        auxiliaryWeightedSummand (phiJetPolynomial k) n (15/8192) / (256:ℝ)^(k+1))| ≤
      (2:ℝ)^(-9000:ℤ) := by
  apply abs_witness_negativeJet_truncation (P:=9000) (N:=221) (by decide)
    (hk.trans (by decide)) (by norm_num) (by norm_num)
  have h := mul_le_mul (show (3:ℝ) ≤ Real.pi from Real.pi_gt_three.le)
    (Real.one_le_exp (show 0 ≤ (4:ℝ)*(15/8192) by norm_num))
    (by norm_num) Real.pi_pos.le
  calc
    _ ≤ (221:ℝ)^2 * (3*1) := by norm_num
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

#print axioms abs_witness_negativeJet_truncation
#print axioms rank500_negativeJet_tail_cutoff

end Nuttall
