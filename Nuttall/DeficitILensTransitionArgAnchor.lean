import Nuttall.DeficitILensEndpointDerivatives
import Nuttall.DeficitIEndpointTwoLipAngularRegions

/-! Actual transition anchor for the two-lip angle classifier.
Uses the exact cutoff and the true model coordinate, with no
additional analytic or global contour hypothesis. -/
namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section
set_option autoImplicit false

def lensTurnAngleAtSq (ρ c₁ C₁ : ℝ) (x : ℝ) : ℝ :=
  Real.pi-lensAlpha ρ c₁ C₁ (Real.sqrt x)

/-- The transition basepoint is in the correct principal
slit and equals its signed actual angle, with positive
angular separation from the opposite lip. -/
theorem actual_lensTransition_arg_anchor
    {ρ c₁ C₁ r : ℝ} (B : LensTransitionRange ρ c₁ C₁ r) (tipUpper right : Bool) :
    let side := endpointLensUpper tipUpper right
    let z₀ := lensTransition ρ c₁ C₁ side r
    let A := lensTurnAngleAtSq ρ c₁ C₁
    z₀∈Complex.slitPlane ∧ ContinuousAt A (‖z₀‖^2) ∧ 0<A (‖z₀‖^2) ∧
      z₀.arg=endpointSignedLipAngle tipUpper right A (‖z₀‖^2) := by
  intro side z₀ A
  have hd := mul_pos B.hC B.hρ
  have hr : 0<r := hd.trans_le B.hlo
  let α := lensAlpha ρ c₁ C₁ r
  have hCut := (lensCutoff_bounds ρ C₁ r hd).1
  have hb := lensBlend_bounds ρ c₁ C₁ r (lensCutoff ρ C₁ r)
    B.hρ B.hc B.hC B.hsmall B.hlo hCut.1 hCut.2
  have hα : 0<α := hb.1.trans_le hb.2.1
  have hα' : α≤Real.pi/3 := hb.2.2
  have hn : ‖z₀‖=r := lensPoint_norm r side _ hr.le
  have ht : z₀.arg=lensAngle side α := lensPoint_arg r side α hr hα hα'
  have hN : z₀≠0 := by
    intro H
    rw [H,norm_zero] at hn
    exact hr.ne' hn.symm
  have hAnglePos : 0<Real.pi-α := by linarith [Real.pi_pos]
  have hAngleNeg : -(Real.pi-α)<0 := neg_lt_zero.mpr hAnglePos
  have hAngleUpper : Real.pi-α<Real.pi := sub_lt_self _ hα
  have hz : z₀∈Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg,ht]
    refine ⟨?_,hN⟩
    by_cases h : side=true
    · simpa [lensAngle,h] using hAngleUpper.ne
    · have hN' : -(Real.pi-α)≠Real.pi := by linarith [Real.pi_pos]
      simpa [lensAngle,h] using hN'
  have hs : Real.sqrt (r^2)=r := Real.sqrt_sq hr.le
  have hCont : ContinuousAt (lensAlpha ρ c₁ C₁) r := (lensAlpha_jet B).1.continuousAt
  have hA : ContinuousAt A (‖z₀‖^2) := by
    have H : ContinuousAt Real.sqrt (r^2) := Real.continuous_sqrt.continuousAt
    have H' : ContinuousAt (fun x => lensAlpha ρ c₁ C₁ (Real.sqrt x)) (r^2) :=
      (show ContinuousAt (lensAlpha ρ c₁ C₁) (Real.sqrt (r^2)) by rwa [hs]).comp H
    rw [hn]
    exact continuousAt_const.sub H'
  refine ⟨hz,hA,?_,?_⟩
  · simpa only [A,lensTurnAngleAtSq,hn,hs] using hAnglePos
  · rw [ht]
    simp only [A,lensTurnAngleAtSq,hn,hs,endpointSignedLipAngle] <;> rfl

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_lensTransition_arg_anchor
