import Nuttall.OscillationSupremumRate
import Nuttall.PhiOscillationRate

namespace Nuttall

open Filter
open scoped ENNReal

/-- Lemma 3.2 in its literal normalized liminf form. The count takes the
supremum over all strict finite samples of the derivative on (0,∞). -/
theorem phi_derivative_sign_variation_liminf :
    ENNReal.ofReal (2/Real.pi^2) ≤ liminf (fun k : ℕ =>
      positiveSignVariationCount (iteratedDeriv k W5.Phi) /
        ENNReal.ofReal ((k:ℝ)*Real.log (k:ℝ))) atTop :=
  liminf_positiveSignVariationCount_ge (fun k => iteratedDeriv k W5.Phi)
    (by positivity) (fun _ ha ha' => eventually_phiOscillationAtRate ha ha')

#print axioms phi_derivative_sign_variation_liminf

end Nuttall
