import Nuttall.DeficitIAiryPhysicalMatrixReflection
import Nuttall.DeficitIAiryLowerReflection

namespace Nuttall.DeficitI.Airy.Saddle

open Complex
open scoped ComplexConjugate Matrix
noncomputable section

private theorem d7PolarPower_reflect (r θ α : ℝ) :
    d7PolarPower r (-θ) α = conj (d7PolarPower r θ α) := by
  unfold d7PolarPower d7Phase
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  push_cast
  simp [map_mul, Complex.conj_I] <;> ring

private theorem reflected_diagonal (a b : ℂ) :
    d7Reflection true (Matrix.diagonal ![a,b]) =
      Matrix.diagonal ![conj a,conj b] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [d7Reflection, d7ReflectionGauge, d7EntryConj, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.map_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

theorem physical_d7B0Inverse_height_reflection (z : ℂ) (θ : ℝ) :
    d7B0Inverse (conj z) (-θ) = d7Reflection true (d7B0Inverse z θ) := by
  have hc : d7ConstantInverse = d7Reflection true d7ConstantInverse := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [d7ConstantInverse, d7Scale, d7Reflection, d7ReflectionGauge, d7EntryConj,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Fin.sum_univ_two, Complex.conj_I, map_div₀]
  unfold d7B0Inverse d7LeftInverse
  rw [d7Reflection_mul, ← hc, reflected_diagonal, Complex.norm_conj,
    d7PolarPower_reflect, d7PolarPower_reflect]

theorem physical_d7RightInverse_height_reflection (z : ℂ) (θ : ℝ) :
    d7RightInverse (conj z) (-θ) = d7Reflection true (d7RightInverse z θ) := by
  have H (b : Bool) : d7ColumnExp (conj z) (-θ) b = conj (d7ColumnExp z θ b) := by
    cases b <;>
      simp [d7ColumnExp, Complex.norm_conj, d7PolarPower_reflect, ← Complex.exp_conj, map_neg,
        map_mul, map_div₀, Complex.conj_ofNat]
  unfold d7RightInverse
  rw [reflected_diagonal, H true, H false]

/-- Literal lower factors on the reflected upper-right Airy sector.
The two D factors are indispensable: omitting them gives a sign-gauged
Airy block but the actual reflected outer N has no such gauge. -/
def d7LowerCorrectedBlock (z : ℂ) (θ : ℝ) : Mat :=
  d7ReflectionGauge true *
    (d7B0Inverse z θ * physicalAiryMatrix z .upperRight * d7RightInverse z θ) *
    d7ReflectionGauge true

set_option maxHeartbeats 1000000 in
theorem d7LowerCorrectedBlock_reflection (z : ℂ) (θ : ℝ) :
    d7LowerCorrectedBlock (conj z) (-θ) =
      d7EntryConj (d7B0Inverse z θ * physicalAiryMatrix z .lowerRight *
        d7RightInverse z θ) := by
  unfold d7LowerCorrectedBlock
  rw [physical_d7B0Inverse_height_reflection, physicalAiryMatrix_reflect_lowerRight,
    physical_d7RightInverse_height_reflection, ← d7Reflection_mul, ← d7Reflection_mul]
  unfold d7Reflection
  let D := d7ReflectionGauge true
  have hD : D*D = 1 := d7ReflectionGauge_sq true
  let B := d7EntryConj (d7B0Inverse z θ * (physicalAiryMatrix z .lowerRight * d7RightInverse z θ))
  change D*(D*B*D)*D = d7EntryConj (d7B0Inverse z θ * physicalAiryMatrix z .lowerRight * d7RightInverse z θ)
  have hB : B = d7EntryConj (d7B0Inverse z θ * physicalAiryMatrix z .lowerRight * d7RightInverse z θ) := by
    simp only [B, mul_assoc]
  rw [← hB]
  calc
    D*(D*B*D)*D = (D*D)*B*(D*D) := by simp only [mul_assoc]
    _ = B := by rw [hD,one_mul,mul_one]

end
end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.physical_d7B0Inverse_height_reflection
#print axioms Nuttall.DeficitI.Airy.Saddle.physical_d7RightInverse_height_reflection
#print axioms Nuttall.DeficitI.Airy.Saddle.d7LowerCorrectedBlock_reflection
