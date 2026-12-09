import Nuttall.WitnessNativeThetaDyadicBound
import W5.ThetaPhiSummability

namespace Nuttall

open scoped BigOperators

/-- The factorisation used by the native real kernel samples. -/
theorem witness_phi_eq_exp_mul_native_mass (t : ℝ) :
    W5.Phi t = Real.exp t * ∑' n : ℕ,
      witnessThetaMassTerm (Real.pi*Real.exp (4*t)) n := by
  rw [W5.Phi_eq_tsum_phiSummand,← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold W5.phiSummand witnessThetaMassTerm
  dsimp only
  rw [show (9:ℝ)*t=t+2*(4*t) by ring,show (5:ℝ)*t=t+4*t by ring,
    Real.exp_add,Real.exp_add]
  rw [show Real.exp (2*(4*t)) = (Real.exp (4*t))^2 by
    rw [← Real.exp_nat_mul]; norm_num]
  rw [show -(n:ℝ)^2*Real.pi*Real.exp (4*t) =
      -(Real.pi*Real.exp (4*t)*(n:ℝ)^2) by ring]
  ring

#print axioms witness_phi_eq_exp_mul_native_mass

end Nuttall
