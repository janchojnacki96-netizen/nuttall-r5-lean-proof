import Nuttall.PointWitnessRank142OriginData
import Nuttall.WeightedThetaDerivativeDirect
import Nuttall.WitnessParity

namespace Nuttall

/-- At the origin, the 43 negative-index coefficients with odd derivative
order agree exactly with the corresponding real theta jets. No bound on
an approximation to these jets is needed. -/
theorem witness142_odd_origin_jet_eq_stored_center {a : ℕ}
    (ha : 196 ≤ a) (hb : a < 283) (hodd : Odd (a - 196)) :
    iteratedDeriv (a - 196) W5.Phi 0 =
      (centerArithmetic142.coefficients[a]?.getD 0 : ℝ) := by
  rw [iteratedDeriv_even_origin_eq_zero_of_odd phi_even_direct hodd,
    witness142_coeff_zero_of_odd ha hb hodd]
  simp

#print axioms witness142_odd_origin_jet_eq_stored_center

end Nuttall
