import Nuttall.PointWitnessRank142OriginAssembly
import Nuttall.PointWitnessRank142NegativeSound
import Nuttall.WeightedThetaDerivativeDirect

namespace Nuttall

open MeasureTheory Set

/-- All 87 origin-derivative entries are discharged. Only the positive
unscaled moment enclosures remain as hypotheses for the rank-142 signs. -/
theorem pointWitness142_of_positive_origin_enclosures
    (hpos : ∀ a < 196,
      |(∫ u in Ici (0:ℝ), W5.Phi u*((256*u)^(195-a)/((195-a).factorial:ℝ))) -
         (centerArithmetic142.positiveCenterUnits 512 a
           (witness142PositiveCenterOffsets[a]?.getD 0):ℝ)/(centerArithmetic142.scale:ℝ)| ≤
            (2:ℝ)^(-3580:ℤ)) :
    (∀ p : ℕ, p ≤ 141 → 0 < kernelMinorSign p * wronskian (psi 196) p 0) ∧
    kernelMinorSign 142 * wronskian (psi 196) 142 0 < 0 ∧
    ((197 : ℕ):ℕ∞) ≤ kernelIntegrationOrder 142 :=
  pointWitness142_of_even_origin_enclosures phi_even_direct hpos rank142_even_origin_enclosures

#print axioms pointWitness142_of_positive_origin_enclosures

end Nuttall
