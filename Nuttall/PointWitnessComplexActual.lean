import Nuttall.PointWitnessComplexSeries
import W5.ThetaPhiSummability

namespace Nuttall

/-- The absolutely convergent complex series restricts to the original
theta kernel, term for term, on the full real axis. -/
theorem phiWitnessComplex_ofReal (t : ℝ) :
    phiWitnessComplex (t:ℂ) = (W5.Phi t:ℂ) := by
  rw [phiWitnessComplex,W5.Phi_eq_tsum_phiSummand,Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  unfold phiComplexSummand phiComplexCoordinate W5.phiSummand
  push_cast
  rw [show (9:ℂ)*(t:ℂ) = (t:ℂ)+(2:ℕ)*(4*(t:ℂ)) by ring,
    show (5:ℂ)*(t:ℂ) = (t:ℂ)+4*(t:ℂ) by ring,Complex.exp_add,Complex.exp_add,
    Complex.exp_nat_mul]
  ring

theorem phiWitnessComplex_even_realAxis_of_phi_even (h_even : Function.Even W5.Phi)
    (t : ℝ) : phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ) := by
  rw [← Complex.ofReal_neg,phiWitnessComplex_ofReal,phiWitnessComplex_ofReal,h_even]

#print axioms phiWitnessComplex_ofReal

end Nuttall
