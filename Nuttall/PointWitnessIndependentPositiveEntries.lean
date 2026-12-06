import Nuttall.PointWitnessIndependentReplayScale
import Nuttall.PointWitnessIndependentReplayData
import Nuttall.PointWitnessRank142OriginData

namespace Nuttall

open PointWitnessArithmeticData

theorem witness500_replay_scale : arithmeticWitness500Dyadic.scale = 2^9512 := by
  native_decide

/-- A rank-142 positive input within the independent replay radius is
inside the interval used by the integer sign proof. -/
theorem witness142_positive_entry_of_independent_radius {j : ℕ} (hj : j<196) {x : ℝ}
    (hreal : |x-((((2^512:ℤ)*witness142IndependentReplay[j]?.getD 0:ℤ):ℝ)/
      (centerArithmetic142.scale:ℝ))| ≤ (2:ℝ)^(-3581:ℤ)) :
    |(centerArithmetic142.scale:ℝ)*x-(centerArithmetic142.coefficients[j]?.getD 0:ℤ)| ≤
      (centerArithmetic142.errorBound:ℝ) := by
  exact centerArithmetic142.enclosure_of_unscaled_independent_replay
    (p:=1931) (q:=5512) hj witness142_origin_data.2 (by decide)
    witness142PositiveCenterMargins_checked witness142_independent_replay_checked.2 hreal

/-- Same implication at the rank-500 point, with its own scale and
bound; neither implication validates the independent FFT itself. -/
theorem witness500_positive_entry_of_independent_radius {j : ℕ} (hj : j<767) {x : ℝ}
    (hreal : |x-((((2^512:ℤ)*witness500IndependentReplay[j]?.getD 0:ℤ):ℝ)/
      (arithmeticWitness500Dyadic.scale:ℝ))| ≤ (2:ℝ)^(-6449:ℤ)) :
    |(arithmeticWitness500Dyadic.scale:ℝ)*x-(arithmeticWitness500Dyadic.coefficients[j]?.getD 0:ℤ)| ≤
      (arithmeticWitness500Dyadic.errorBound:ℝ) := by
  exact arithmeticWitness500Dyadic.enclosure_of_unscaled_independent_replay
    (p:=3063) (q:=9512) hj witness500_replay_scale (by decide)
    witness500PositiveCenterMargins_checked witness500_independent_replay_checked.2 hreal

#print axioms witness142_positive_entry_of_independent_radius
#print axioms witness500_positive_entry_of_independent_radius

end Nuttall
