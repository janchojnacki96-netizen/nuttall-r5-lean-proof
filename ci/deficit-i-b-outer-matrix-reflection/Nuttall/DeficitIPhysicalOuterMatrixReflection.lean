import Nuttall.DeficitIOuterModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.OuterModel

open Nuttall.DeficitI.JumpAlgebra
open scoped ComplexConjugate Matrix

noncomputable section

private theorem conj_gauge (d : ℂ) :
    (JumpAlgebra.gauge d).map conj = JumpAlgebra.gauge (conj d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gauge, Matrix.map_apply, Complex.conj_inv]

private theorem conj_gaugeInv (d : ℂ) :
    (JumpAlgebra.gaugeInv d).map conj = JumpAlgebra.gaugeInv (conj d) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gaugeInv, Matrix.map_apply, Complex.conj_inv]

/-- Entrywise conjugation exchanges the two diagonal slots in the
basis defining the literal outer model. In particular the reflected
quarter root is reciprocal to the conjugated one. -/
theorem outer0_reflection_reciprocal (g : ℂ) :
    (outer0 g).map conj = outer0 ((conj g)⁻¹) := by
  have hTwo : conj (2:ℂ) = 2 := by simp only [Complex.conj_ofNat]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [outer0, outerBasis, outerBasisInv, JumpAlgebra.gaugeInv, Matrix.mul_fin_two,
      Matrix.map_apply, Complex.conj_inv, Complex.conj_ofReal, hTwo] <;> ring

theorem outerModel_reflection_reciprocal (dinf g d : ℂ) :
    (outerModel dinf g d).map conj =
      outerModel (conj dinf) ((conj g)⁻¹) (conj d) := by
  unfold outerModel
  rw [Matrix.map_mul (f := conj), Matrix.map_mul (f := conj), conj_gaugeInv,
    outer0_reflection_reciprocal, conj_gauge]

theorem outerModelInv_reflection_reciprocal (dinf g d : ℂ) :
    (outerModelInv dinf g d).map conj =
      outerModelInv (conj dinf) ((conj g)⁻¹) (conj d) := by
  unfold outerModelInv
  rw [Matrix.map_mul (f := conj), Matrix.map_mul (f := conj), conj_gaugeInv,
    outer0_reflection_reciprocal, conj_gauge, Complex.conj_inv]

end
end Nuttall.DeficitI.OuterModel

#print axioms Nuttall.DeficitI.OuterModel.outer0_reflection_reciprocal
#print axioms Nuttall.DeficitI.OuterModel.outerModel_reflection_reciprocal
#print axioms Nuttall.DeficitI.OuterModel.outerModelInv_reflection_reciprocal
