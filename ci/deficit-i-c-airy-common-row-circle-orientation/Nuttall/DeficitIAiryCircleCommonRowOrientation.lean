import Nuttall.DeficitIAiryD7Certificate
import Nuttall.DeficitIJumpAlgebra

/-! Algebra only: the D7 table's reverse Boolean is exactly the
counterclockwise-circle choice when an inside/outside pair uses
one common row S. No existence or limit of such a row is asserted. -/
namespace Nuttall.DeficitI

open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle Nuttall.DeficitI.JumpAlgebra
open scoped Matrix

noncomputable section

set_option autoImplicit false

/-- On a clockwise circle the + side is outside; on a
counterclockwise circle it is inside. These are algebraic
identities for the already verified P and N units and one
common S. No Cauchy normal data or jump norm is used. -/
theorem d7CircleJump_common_row_orientations
    {q ρ κ ε c K W M : ℝ}
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (lower : Bool) (y : Row2) :
    let P : Mat := if lower then T.Pl else d7CircleUpper T
    let N : Matˣ := if lower then T.Nl else T.Nu
    (y ᵥ* (↑N⁻¹ : Mat))=(y ᵥ* P⁻¹) ᵥ* d7CircleJump T lower false ∧
    (y ᵥ* P⁻¹)=(y ᵥ* (↑N⁻¹ : Mat)) ᵥ* d7CircleJump T lower true := by
  intro P N
  obtain ⟨U,hU⟩ := d7CircleUpper_isUnit T B
  have hP : IsUnit P := by
    cases lower
    · exact ⟨U,by simpa only [P,Bool.false_eq_true,ite_false] using hU⟩
    · refine ⟨d7ReflectionUnit false U,?_⟩
      simp only [P,ite_true,d7ReflectionUnit_val,hU,T.hPl,d7CircleUpper]
  obtain ⟨V,hV⟩ := hP
  have hPi : P⁻¹=(↑V⁻¹ : Mat) := by
    apply Matrix.inv_eq_left_inv
    rw [←hV]
    exact V.inv_val
  have hPP : P⁻¹*P=1 := by
    rw [hPi,←hV]
    exact V.inv_val
  have hNN : (↑N⁻¹ : Mat)*(↑N : Mat)=1 := N.inv_val
  have hInv : ((↑N⁻¹ : Mat))⁻¹=(↑N : Mat) :=
    Matrix.inv_eq_right_inv hNN
  have hMatch : d7CircleMatching T lower=P*(↑N⁻¹ : Mat) := by
    cases lower <;> simp [d7CircleMatching,P,N]
  have hRow : y=y ᵥ* (1 : Mat) := (Matrix.vecMul_one _).symm
  constructor
  · have H := row_transport_jump (yp:=y) (ym:=y) (J:=(1:Mat))
      (A:=P⁻¹) (Ai:=P) (B:=(↑N⁻¹ : Mat)) hRow hPP
    simpa only [d7CircleJump,Bool.false_eq_true,ite_false,hMatch,mul_one] using H
  · have H := row_transport_jump (yp:=y) (ym:=y) (J:=(1:Mat))
      (A:=(↑N⁻¹ : Mat)) (Ai:=(↑N : Mat)) (B:=P⁻¹) hRow hNN
    simpa only [d7CircleJump,ite_true,hMatch,Matrix.mul_inv_rev,hInv,mul_one] using H

end

#print axioms Nuttall.DeficitI.d7CircleJump_common_row_orientations

end Nuttall.DeficitI
