import Nuttall.PointWitnessComplexActual
import Nuttall.WeightedThetaDerivativeDirect
import Nuttall.PointWitnessFourierRecovery

namespace Nuttall

/-- Jacobi symmetry supplies the real-axis parity hypothesis for the
actual theta series used in each pointwise witness. -/
theorem phiWitnessComplex_even_realAxis_direct (t : ℝ) :
    phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ) :=
  phiWitnessComplex_even_realAxis_of_phi_even phi_even_direct t

/-- Exact recovery on the sampling grid without a parity assumption.
The configured numerical samples and their errors are separate. -/
theorem hasSum_witnessFourier_exact_grid_actual
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 0 < T) (s : ℕ) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    HasSum (fun k : ℤ => witnessFourierCoefficient t L T s k * (witnessDFTRoot N ^ k)^j)
      (∑' n : ℤ, witnessComplexMoment t L s (((T*(j:ℝ)/(N:ℝ))+(n:ℝ)*T:ℝ):ℂ)) :=
  hasSum_witnessFourier_exact_grid phiWitnessComplex_even_realAxis_direct
    ht ht' hL hL' htL hT s hN j

#print axioms hasSum_witnessFourier_exact_grid_actual

end Nuttall
