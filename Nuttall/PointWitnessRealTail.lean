import Nuttall.WitnessBarePhiGaussian
import W5.ThetaPhiSummability

namespace Nuttall

private theorem phi_eq_witnessBarePhi (u : ℝ) : W5.Phi u = witnessBarePhi u := by
  rw [W5.Phi_eq_tsum_phiSummand]
  rfl

/-- A summable geometric comparison gives a double-exponential upper
bound for the actual theta sum on the nonnegative half-line. -/
theorem phi_le_witness_doubleExp {u : ℝ} (hu : 0 ≤ u) :
    W5.Phi u ≤ 32*Real.exp (u-Real.pi*Real.exp (4*u)/2) := by
  rw [phi_eq_witnessBarePhi]
  exact witnessBarePhi_le_doubleExp hu (W5.phiSummand_summable u)

/-- Uniform integrable tail envelope for the actual nonnegative-index
moment integrands used in the two point witnesses. -/
theorem pointWitness_real_moment_tail_le {t L u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 2)
    (hL : 0 ≤ L) (hL' : L ≤ 256) (hu : 3 ≤ u) (s : ℕ) :
    W5.Phi (t+u)*((L*u)^s/(s.factorial:ℝ)) ≤
      (32*Real.exp (-60000))*Real.exp (-u) := by
  rw [phi_eq_witnessBarePhi]
  exact witnessBarePhi_moment_tail_le ht ht' hL hL' hu s (W5.phiSummand_summable (t+u))

#print axioms phi_le_witness_doubleExp
#print axioms pointWitness_real_moment_tail_le

end Nuttall
