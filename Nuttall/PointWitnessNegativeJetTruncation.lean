import Nuttall.PointWitnessNegativeJetTail
import Nuttall.PhiJetSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Nuttall

open scoped BigOperators

/-- Truncating an even origin derivative to its first N theta terms.
The finite sum still needs a directed interval enclosure when this
is used in an actual point-witness certificate. -/
theorem abs_witness_even_originJet_truncation
    {P k N : ℕ} (hP : 1024 ≤ P) (hk : k ≤ 299) (he : Even k)
    (hcut : 16*((P:ℝ)+100) ≤ (N:ℝ)^2*Real.pi) :
    |(256:ℝ)^(-1-(k:ℤ)) *
      ((-1:ℝ)^k * iteratedDeriv k W5.Phi 0) -
      (∑ n ∈ Finset.range N,
        auxiliaryWeightedSummand (phiJetPolynomial k) n 0 / (256:ℝ)^(k+1))| ≤
      (2:ℝ)^(-(P:ℤ)) := by
  let f (n : ℕ) := auxiliaryWeightedSummand (phiJetPolynomial k) n 0 / (256:ℝ)^(k+1)
  have hs : Summable f :=
    (auxiliaryWeightedSummand_summable (phiJetPolynomial k) 0).div_const _
  have hcut' : 16*((P:ℝ)+100) ≤ (N:ℝ)^2*Real.pi*Real.exp (4*(0:ℝ)) := by
    simpa using hcut
  have ht := norm_witness_negativeJet_tail_le hP hk (t:=0) le_rfl (by norm_num) hcut'
  have htail : |∑' j, f (j+N)| ≤ (2:ℝ)^(-(P:ℤ)) := by
    simpa only [Real.norm_eq_abs, f, add_comm N] using ht
  have hsign : (-1:ℝ)^k = 1 := by
    obtain ⟨j,rfl⟩ := he
    rw [← two_mul, pow_mul]
    norm_num
  have hscale : (256:ℝ)^(-1-(k:ℤ)) = ((256:ℝ)^(k+1))⁻¹ := by
    rw [show -1-(k:ℤ) = -((k+1:ℕ):ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hscale, hsign, one_mul, iteratedDeriv_phi_eq_tsum, ← div_eq_inv_mul]
  have hdiv : (∑' j, auxiliaryWeightedSummand (phiJetPolynomial k) j 0) /
      (256:ℝ)^(k+1) = ∑' j, f j := by simp [f,tsum_div_const]
  rw [hdiv, ← hs.sum_add_tsum_nat_add N]
  change |(∑ n ∈ Finset.range N, f n)+(∑' j, f (j+N))-(∑ n ∈ Finset.range N, f n)| ≤ _
  rw [add_sub_cancel_left]
  exact htail

#print axioms abs_witness_even_originJet_truncation

end Nuttall
