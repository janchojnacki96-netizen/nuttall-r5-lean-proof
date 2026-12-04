import Nuttall.PointWitnessAnalyticAssembly
import Nuttall.PointWitnessRank142ArithmeticChecked

namespace Nuttall

/-- The arithmetic witness is complete. Whether these proposed entries
enclose the actual scaled moments and derivatives is a separate theorem. -/
theorem pointWitness142_signs_and_lower_of_enclosure
    (herr : ∀ i j, |(arithmeticWitness142.scale:ℝ)*
        pointWitnessScaledHankel 256 196 arithmeticWitness142.dimension 0 i j
      -(arithmeticWitness142.b i j:ℝ)| ≤ (arithmeticWitness142.errorBound:ℝ)) :
    (∀ p : ℕ, p ≤ 141 → 0 < kernelMinorSign p * wronskian (psi 196) p 0) ∧
    kernelMinorSign 142 * wronskian (psi 196) 142 0 < 0 ∧
    ((197 : ℕ):ℕ∞) ≤ kernelIntegrationOrder 142 :=
  pointWitness_signs_and_lower_of_checked_enclosure arithmeticWitness142
    (by norm_num) le_rfl arithmeticWitness142_checked arithmeticWitness142_packed.1.ge herr

#print axioms pointWitness142_signs_and_lower_of_enclosure

end Nuttall
