import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIIFirstModeD9NativeRayMajorant
import Nuttall.DeficitIIFirstModeUpperRightCircleBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound LowerEndpointGraph
open Airy Airy.Saddle PhysicalVerticalJumpBound LensEndpointAngles LensHorizontalOverlap
open LensPhysicalOrientation SzegoRegularizedTrace SzegoInfinity CurvedQuarterRoot OuterModel JumpAlgebra
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

/-- The actual vertical jump, parametrized from the native attachment
circle, is measurable on either exact ray. Its scalar and both model
factors are continuous away from the old cut. -/
theorem firstMode_native_ray_jump_aestronglyMeasurable
    (G : D10ActualStoppedContour)
    {q a b u h R lam d ε Xr L η B K : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hu : 0<u) (hd : 0<d) (hρ : 0<ε^8) (tip : Bool) :
    let A := firstModeNativeSource G (c61RayIndex G tip)
    AEStronglyMeasurable
      (fun s => firstModeVerticalDelta q a b u h R lam d ε (sideSign tip) χ (ε^8+s))
      (volume.restrict A.support) := by
  classical
  intro A
  let f := fun s => firstModeVerticalDelta q a b u h R lam d ε (sideSign tip) χ (ε^8+s)
  let T := Ioi (0:ℝ)
  let F := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let w := fun s : ℝ => exteriorPhaseRayPoint a b (sideSign tip) (ε^8+s)
  have hc : Continuous w := by unfold w exteriorPhaseRayPoint; fun_prop
  have hf : ContinuousOn f T := by
    intro s hs
    have hs0 : 0<s := hs
    have hb := HS.graph.height_pos
    have hY : (w s).im = if tip then b+(ε^8+s) else -b-(ε^8+s) := by
      cases tip <;> simp [w,sideSign,exteriorPhaseRayPoint,Complex.mul_im, ← Complex.ofReal_pow] <;> ring
    have hIm : (w s).im ≠ 0 := by
      rw [hY]
      cases tip <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        linarith only [hb,hρ,hs0]
    have hSlit : w s ∈ Complex.slitPlane := Or.inr hIm
    have hCut : w s ∉ curvedCut b χ := by
      intro hw
      have h := hw.1
      rw [hY] at h
      cases tip
      · simp only [Bool.false_eq_true,if_false] at h
        linarith only [h.1,hρ,hs0]
      · simp only [if_true] at h
        linarith only [h.2,hρ,hs0]
    let Ni := firstModeOuterModelInv a b d χ
    let N := firstModeOuterValueB16 a b d χ
    have hNi : ContinuousAt Ni (w s) := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      exact (firstModeOuterModelInv_analyticAt_signed HS hCut i j).continuousAt
    have hU : IsUnit (Ni (w s)) := by
      change IsUnit (firstModeOuterModelInv a b d χ (w s))
      rw [← firstModeOuterUnit_inverse a b d χ (w s)]
      exact ((firstModeOuterUnit a b d χ (w s))⁻¹).isUnit
    have hDet := ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
    have hEq : N = fun z => (Ni z)⁻¹ := by
      funext z
      change (↑(firstModeOuterUnit a b d χ z) : Mat2) = (firstModeOuterModelInv a b d χ z)⁻¹
      rw [← firstModeOuterUnit_inverse, ← Matrix.coe_units_inv]
      simp
    have hN : ContinuousAt N (w s) := by
      rw [hEq]
      exact (physical_matrix_inverse_continuousAt hDet).tendsto.comp hNi.tendsto
    have hF : AnalyticAt ℂ F (w s) :=
      (actual_curvedG_and_phase_analytic_nonreal_off_cut
        (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
        hb hu HS.graph.graph_cont HS.graph.left_end HS.graph.right_end
        (fun y hy => (HS.graph.graph_value y hy).1) hCut hIm).2
    have hScalar : ContinuousAt
        (fun z => firstModePrefactor d z * Complex.exp ((q:ℂ)*F z)) (w s) :=
      (firstModePrefactor_analyticAt_B18 hd hSlit).continuousAt.mul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hF.continuousAt))
    have hNil : ContinuousAt
        (fun z => verticalNilpotent (firstModePrefactor d z * Complex.exp ((q:ℂ)*F z))) (w s) := by
      apply continuousAt_pi.2
      intro i
      apply continuousAt_pi.2
      intro j
      fin_cases i <;> fin_cases j <;> simp [verticalNilpotent,hScalar,continuousAt_const]
    have hD : ContinuousAt (fun z => N z *
        verticalNilpotent (firstModePrefactor d z * Complex.exp ((q:ℂ)*F z)) * Ni z) (w s) :=
      (hN.mul hNil).mul hNi
    exact (hD.comp hc.continuousAt).continuousWithinAt
  have hS : A.support=T := (G.E tip).analyticSource_support (.inr none)
  have hm : Measurable (T.piecewise f (fun _ => 0)) :=
    hf.measurable_piecewise continuousOn_const measurableSet_Ioi
  letI : TopologicalSpace.PseudoMetrizableSpace Mat2 := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  letI : SecondCountableTopology Mat2 := by
    change SecondCountableTopology (Fin 2 → Fin 2 → ℂ)
    infer_instance
  refine (hm.aestronglyMeasurable (μ:=volume.restrict A.support)).congr ?_
  have hmem : ∀ᵐ s ∂volume.restrict A.support, s∈T := by
    rw [hS]
    exact ae_restrict_mem measurableSet_Ioi
  filter_upwards [hmem] with s hs
  simp [Set.piecewise,hs,f]

end
end Nuttall.DeficitII
