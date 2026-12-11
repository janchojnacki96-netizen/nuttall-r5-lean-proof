import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm

/-! Section 7 lens transform. The exterior, plus lens and minus lens
coefficients are distinct; there is no switch to an upper shear. -/
namespace Nuttall.DeficitI

open Complex
open scoped Matrix
noncomputable section

/-- none = exterior; some true = plus lens; some false = minus lens. -/
def physicalSLensCoefficient (region : Option Bool) (q : ℕ) (f φ : ℂ) : ℂ :=
  match region with
  | none => 0
  | some true => -(f⁻¹ * Complex.exp (-((q:ℂ)*φ)))
  | some false => f⁻¹ * Complex.exp (-((q:ℂ)*φ))

def physicalYUSRow (region : Option Bool) (q : ℕ)
    (ell G f φ Y₁ Y₂ : ℂ) : Fin 2 → ℂ :=
  let g := (q:ℂ)*(G-ell/2)
  let U := Matrix.vecMul ![Y₁,Y₂] (!![Complex.exp (-g),0;0,Complex.exp g] :
    Matrix (Fin 2) (Fin 2) ℂ)
  Matrix.vecMul U (!![1,0;physicalSLensCoefficient region q f φ,1] :
    Matrix (Fin 2) (Fin 2) ℂ)

theorem physicalYUSRow_entries (region : Option Bool) (q : ℕ)
    (ell G f φ Y₁ Y₂ : ℂ) :
    let g := (q:ℂ)*(G-ell/2)
    let e := physicalSLensCoefficient region q f φ
    let S := physicalYUSRow region q ell G f φ Y₁ Y₂
    S 0 = Y₁ * Complex.exp (-g) + (Y₂ * Complex.exp g)*e ∧
    S 1 = Y₂ * Complex.exp g := by
  simp [physicalYUSRow,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

/-- Fixed-q caps for the two Cauchy components and the actual scalars;
the sum of row entry norms controls either entry and a compatible row norm. -/
theorem physicalYUSRow_norm_sum_le
    {region : Option Bool} {q : ℕ} {ell G f φ Y₁ Y₂ : ℂ}
    {B₁ B₂ Aminus Aplus D : ℝ}
    (hB₁ : ‖Y₁‖ ≤ B₁) (hB₂ : ‖Y₂‖ ≤ B₂)
    (hAm : ‖Complex.exp (-((q:ℂ)*(G-ell/2)))‖ ≤ Aminus)
    (hAp : ‖Complex.exp ((q:ℂ)*(G-ell/2))‖ ≤ Aplus)
    (hD : ‖f⁻¹ * Complex.exp (-((q:ℂ)*φ))‖ ≤ D) :
    let S := physicalYUSRow region q ell G f φ Y₁ Y₂
    ‖S 0‖+‖S 1‖ ≤ B₁*Aminus+B₂*Aplus*(D+1) := by
  intro S
  obtain ⟨h₀,h₁⟩ := physicalYUSRow_entries region q ell G f φ Y₁ Y₂
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hD
  have he : ‖physicalSLensCoefficient region q f φ‖ ≤ D := by
    cases region with
    | none => simpa [physicalSLensCoefficient] using hD₀
    | some h => cases h <;> simpa [physicalSLensCoefficient] using hD
  have H₁ : ‖Y₁ * Complex.exp (-((q:ℂ)*(G-ell/2)))‖ ≤ B₁*Aminus := by
    rw [Complex.norm_mul]
    exact mul_le_mul hB₁ hAm (norm_nonneg _) ((norm_nonneg _).trans hB₁)
  have H₂ : ‖Y₂ * Complex.exp ((q:ℂ)*(G-ell/2))‖ ≤ B₂*Aplus := by
    rw [Complex.norm_mul]
    exact mul_le_mul hB₂ hAp (norm_nonneg _) ((norm_nonneg _).trans hB₂)
  change ‖S 0‖ + ‖S 1‖ ≤ _
  rw [show S 0 = _ from h₀,show S 1 = _ from h₁]
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have H₃ : ‖(Y₂ * Complex.exp ((q:ℂ)*(G-ell/2))) *
      physicalSLensCoefficient region q f φ‖ ≤ B₂*Aplus*D := by
    rw [Complex.norm_mul]
    exact mul_le_mul H₂ he (norm_nonneg _) ((norm_nonneg _).trans H₂)
  exact (add_le_add (add_le_add H₁ H₃) H₂).trans_eq (by ring)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalYUSRow_entries
#print axioms Nuttall.DeficitI.physicalYUSRow_norm_sum_le
