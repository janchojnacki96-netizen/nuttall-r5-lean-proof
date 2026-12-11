import Nuttall.DeficitIMellinActualExteriorRayJump
import Nuttall.DeficitIPhysicalVerticalOuterBound

/-! Literal bridge from the D1 exterior-row normalization to the
B44b physical vertical factor used at the C50/C51 circles. The
coordinate and outer-model equalities are exact. Identifying the
exponential with the signed exterior phase remains a separate
input to the final equality, not a guessed sector convention. -/
namespace Nuttall.DeficitI

open Complex
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.PhysicalVerticalOuterBound
open Nuttall.DeficitI.PhysicalVerticalJumpBound
open Nuttall.DeficitI.JumpAlgebra
open scoped Matrix

noncomputable section

set_option autoImplicit false

/-- The literal positive arclength and real normal shift in the
exterior-row module use the very same vertical phase coordinate. -/
theorem physicalMellinTailPoint_eq_exteriorPhaseRayPoint_add
    (a b σ x s : ℝ) :
    physicalMellinTailPoint a b σ x s = exteriorPhaseRayPoint a b σ s+(x:ℂ) := by
  unfold physicalMellinTailPoint exteriorPhaseRayPoint cartPoint
  push_cast
  ring

/-- At the literal disk radius the D8 exterior ray starts at the
vertical phase point on the same circle, on either side. -/
theorem actualExteriorVerticalCircle_attachment_coordinate
    {a b ρ σ : ℝ} (hσ : σ=1 ∨ σ= -1) (hρ : 0≤ρ) :
    let w := exteriorPhaseRayPoint a b σ ρ
    w = (if σ=1 then cauchyD8UpperOutRay a b ρ 0 else cauchyD8LowerOutRay a b ρ 0) ∧
      ‖w-exteriorPhaseRayPoint a b σ 0‖=ρ := by
  intro w
  refine ⟨?_,exteriorPhaseRayPoint_dist_tip hσ hρ⟩
  have hW : physicalMellinTailPoint a b σ 0 ρ=w := by
    simpa only [w,Complex.ofReal_zero,add_zero] using
      physicalMellinTailPoint_eq_exteriorPhaseRayPoint_add a b σ 0 ρ
  rw [←hW]
  rcases hσ with hs|hs
  · simpa only [hs,if_pos (show (1:ℝ)=1 from rfl),if_true,add_zero,Complex.ofReal_zero] using
      physicalMellinTailPoint_D8Upper a b ρ 0 0
  · have hh : (-1:ℝ)≠1 := by norm_num
    simpa only [hs,if_neg hh,add_zero,Complex.ofReal_zero] using
      physicalMellinTailPoint_D8Lower a b ρ 0 0

/-- Both exact factors in the exterior trace are the B44b
vertical outer factors on the specified same graph and weight. -/
theorem physicalMellinOuterMatrices_eq_vertical
    (a b d σ s : ℝ) (χ : ℝ→ℝ) :
    let w := exteriorPhaseRayPoint a b σ s
    physicalMellinOuterModel a b d χ w =
        verticalOuterModel a b σ χ (deriv χ) (weightLog d) s ∧
      physicalMellinOuterModelInv a b d χ w =
        verticalOuterModelInv a b σ χ (deriv χ) (weightLog d) s :=
  ⟨rfl,rfl⟩

/-- Once the exact exterior scalar exponential is identified, the
signed jump of the literal row is the B44b vertical jump with
exactly these same N,N⁻¹. The scalar identity is explicit in the
statement so no change of G, ell or phase branch is hidden. -/
theorem physicalMellinExteriorRayJump_sub_one_eq_verticalDelta
    (q : ℕ) (a b u h R lam d ε σ s : ℝ) (χ : ℝ→ℝ) (ell : ℂ) :
    let w := exteriorPhaseRayPoint a b σ s
    let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
    let φ := exteriorPhysicalPhase a b u h R lam ε σ w
    physicalMellinExpWeight q d ε w*E*E =
      Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ) →
    physicalMellinExteriorRayJump q a b u h R lam d ε χ ell w-1 =
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s := by
  intro w E φ hExp
  have hV := physicalVerticalDelta_eq_conjugated_jump_sub_one
    (N:=verticalOuterModel a b σ χ (deriv χ) (weightLog d))
    (Ni:=verticalOuterModelInv a b σ χ (deriv χ) (weightLog d))
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) (σ:=σ) (q:=(q:ℝ)) (d:=d) (t:=s)
    (verticalOuterModel_right_inverse a b σ χ (deriv χ) (weightLog d) s)
  change physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
      (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s =
    verticalOuterModel a b σ χ (deriv χ) (weightLog d) s *
      upper (Complex.exp (weightLog d w)*Complex.exp ((q:ℂ)*φ)) *
        verticalOuterModelInv a b σ χ (deriv χ) (weightLog d) s-1 at hV
  rw [hV]
  unfold physicalMellinExteriorRayJump
  change physicalMellinOuterModel a b d χ w*upper (physicalMellinExpWeight q d ε w*E*E)*
      physicalMellinOuterModelInv a b d χ w-1=_
  rw [hExp]
  rfl

end

#print axioms Nuttall.DeficitI.actualExteriorVerticalCircle_attachment_coordinate
#print axioms Nuttall.DeficitI.physicalMellinOuterMatrices_eq_vertical
#print axioms Nuttall.DeficitI.physicalMellinExteriorRayJump_sub_one_eq_verticalDelta

end Nuttall.DeficitI
