import Nuttall.DeficitIAiryPhysicalSchwarz
import Nuttall.DeficitIAiryLowerReflection
import Nuttall.DeficitIAiryPhysicalModel

namespace Nuttall.DeficitI.Airy

open Complex
open scoped ComplexConjugate Matrix

noncomputable section

private theorem conj_airy_omega : conj omega = omega ^ 2 := by
  unfold omega
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
  have h : conj (2*(Real.pi:ℂ)*I/3) =
      (2:ℂ)*(2*(Real.pi:ℂ)*I/3)-(2*(Real.pi:ℂ)*I) := by
    simp [map_mul, map_div₀, Complex.conj_ofNat, Complex.conj_I] <;> ring
  rw [h]
  push_cast
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

private theorem airy_column_upper_schwarz (z : ℂ) {j k : ℕ}
    (hjk : conj (omega^j) = omega^k) :
    airyColumn AiVertical k (conj z) 0 = conj (airyColumn AiVertical j z 0) := by
  have hpoint : omega^k * conj z = conj (omega^j*z) := by rw [map_mul,hjk]
  change ((Real.sqrt (2*Real.pi):ℝ):ℂ)*(omega^k*AiVertical (omega^k*conj z)) =
    conj (((Real.sqrt (2*Real.pi):ℝ):ℂ)*(omega^j*AiVertical (omega^j*z)))
  rw [hpoint, AiVertical_schwarz]
  simp only [map_mul, Complex.conj_ofReal, hjk]

private theorem airy_column_lower_schwarz (z : ℂ) {j k : ℕ}
    (hjk : conj (omega^j) = omega^k) :
    airyColumn AiVertical k (conj z) 1 = -conj (airyColumn AiVertical j z 1) := by
  have hder (n : ℕ) (x : ℂ) :
      deriv (rotated AiVertical n) x = (omega^n)^2 *
        deriv AiVertical (omega^n*x) :=
    (airy_rotated_hasDerivAt AiVertical AiVertical_entire n x).deriv
  have hpoint : omega^k * conj z = conj (omega^j*z) := by rw [map_mul,hjk]
  change ((Real.sqrt (2*Real.pi):ℝ):ℂ)*(-I*deriv (rotated AiVertical k) (conj z)) =
    -conj (((Real.sqrt (2*Real.pi):ℝ):ℂ)*(-I*deriv (rotated AiVertical j) z))
  rw [hder, hder, hpoint, AiVertical_deriv_schwarz]
  simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I, neg_neg, hjk]
  ring

/-- The literal Airy matrix changes by the diagonal sign gauge on
both sides, not by plain entrywise conjugation. -/
theorem physicalAiryMatrix_reflect_lowerRight (z : ℂ) :
    physicalAiryMatrix (conj z) .upperRight =
      Saddle.d7Reflection true (physicalAiryMatrix z .lowerRight) := by
  have h0 : conj (omega^(0:ℕ)) = omega^(0:ℕ) := by simp
  have h1 : conj (omega^(1:ℕ)) = omega^(2:ℕ) := by simpa using conj_airy_omega
  have h00 := airy_column_upper_schwarz z h0
  have h01 := airy_column_lower_schwarz z h0
  have h10 := airy_column_upper_schwarz z h1
  have h11 := airy_column_lower_schwarz z h1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [physicalAiryMatrix, sectorMatrix, columns, Saddle.d7Reflection,
      Saddle.d7ReflectionGauge, Saddle.d7EntryConj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
      Fin.sum_univ_two]
  · exact h00
  · exact congrArg (fun w : ℂ => -w) h10
  · exact h01
  · simpa using congrArg (fun w : ℂ => -w) h11

end
end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.physicalAiryMatrix_reflect_lowerRight
