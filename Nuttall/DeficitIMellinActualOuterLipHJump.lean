import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIAiryActualCircleValueFields

namespace Nuttall.DeficitI
open Complex JumpAlgebra OuterLog LowerEndpointGraph CurvedRoot
open scoped Matrix
noncomputable section

/-- Literal jump receipt for an upward physical opened lip outside
the disks. The left lip has exterior plus and opened plus-lens
minus; the right lip has opened minus-lens plus and exterior minus.
Both therefore have the same signed lower shear before conjugation
by the same exterior N. -/
theorem actual_mellin_outer_lip_H_pointwise_jump
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell w : ℂ)
    (leftLip : Bool) :
    let rPlus : Option Bool := if leftLip then none else some false
    let rMinus : Option Bool := if leftLip then some true else none
    let f := Complex.exp (weightLog d w)
    let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let β := f⁻¹*Complex.exp (-((q:ℂ)*φ))
    let N := actualD7OuterUnit a b d χ (deriv χ) w
    let Splus := physicalMellinLensRow rPlus q p a b u h R lam d ε χ c ell w
    let Sminus := physicalMellinLensRow rMinus q p a b u h R lam d ε χ c ell w
    let Hplus := Splus ᵥ* (↑N⁻¹ : Mat2)
    let Hminus := Sminus ᵥ* (↑N⁻¹ : Mat2)
    let J := (N:Mat2)*lower β*(↑N⁻¹:Mat2)
    Hplus = Hminus ᵥ* J := by
  intro rPlus rMinus f φ β N Splus Sminus Hplus Hminus J
  let U := physicalMellinNormalizedRow q p a b u h R lam d ε χ c ell w
  let V : Row2 := ![U.1,U.2]
  have hL (r : Option Bool) :
      physicalMellinLensRow r q p a b u h R lam d ε χ c ell w =
        V ᵥ* lower (physicalSLensCoefficient r q f φ) := by
    ext i
    fin_cases i <;>
      simp [physicalMellinLensRow,V,U,f,φ,lower,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  have hS : Splus = Sminus ᵥ* lower β := by
    change physicalMellinLensRow rPlus q p a b u h R lam d ε χ c ell w =
      physicalMellinLensRow rMinus q p a b u h R lam d ε χ c ell w ᵥ* lower β
    rw [hL,hL]
    cases leftLip
    · have hp : physicalSLensCoefficient rPlus q f φ=β := rfl
      have hm : physicalSLensCoefficient rMinus q f φ=0 := rfl
      rw [hp,hm,lower_zero,Matrix.vecMul_one]
    · have hp : physicalSLensCoefficient rPlus q f φ=0 := rfl
      have hm : physicalSLensCoefficient rMinus q f φ= -β := rfl
      rw [hp,hm,lower_zero,Matrix.vecMul_one]
      exact lens_left_edge V β
  change Splus ᵥ* (↑N⁻¹ : Mat2) =
    (Sminus ᵥ* (↑N⁻¹ : Mat2)) ᵥ* ((N:Mat2)*lower β*(↑N⁻¹:Mat2))
  have hN : (↑N⁻¹ : Mat2)*(N:Mat2)=1 := N.inv_mul
  rw [hS,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,← mul_assoc,← mul_assoc,hN,one_mul]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_outer_lip_H_pointwise_jump
