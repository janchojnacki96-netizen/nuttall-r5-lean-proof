import Nuttall.DeficitIAiryActualCircleValueFields

/-! The actual physical outer-lip jump written as I+Δ, with Δ
literally the B43 field. The algebra introduces neither a separate
outer model nor a bank-dependent sign. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex TruncatedDeformation CurvedRoot CurvedQuarterRoot
open SzegoRegularizedTrace SzegoInfinity OuterLog OuterPhysicalPrefactor
open JumpAlgebra Airy
open scoped Matrix

set_option autoImplicit false

theorem actual_outer_lip_jump_eq_one_add_physicalDelta
    (a b d q : ℝ) (χ χ' : ℝ → ℝ) (w φ : ℂ) :
    let N := actualD7OuterUnit a b d χ χ' w
    (↑N : Mat2) * lower ((Complex.exp (weightLog d w))⁻¹ *
      Complex.exp (-((q:ℂ)*φ))) * (↑N⁻¹ : Mat2) =
      1 + physicalOuterLensDelta a b d q χ χ' w φ := by
  intro N
  have hNV := actualD7OuterUnit_value a b d χ χ' w
  dsimp only [N]
  rw [hNV.1,hNV.2]
  have H := outerLensDelta_eq_conjugated_lower_sub_one (q:=q)
    (f:=Complex.exp (weightLog d w)) (φ:=φ)
    (szegoInfinity_ne_zero a b χ χ' (weightLog d))
    (curvedGamma_ne_zero a b χ w)
    (show szegoFunction a b χ χ' (weightLog d) w ≠ 0 from Complex.exp_ne_zero _)
  rw [← neg_mul]
  simpa only [physicalOuterLensDelta] using
    (sub_eq_iff_eq_add.mp H.symm).trans (add_comm _ _)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_outer_lip_jump_eq_one_add_physicalDelta
