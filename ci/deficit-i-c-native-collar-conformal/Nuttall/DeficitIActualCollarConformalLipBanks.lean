import Nuttall.DeficitIEndpointConformalNativeRadius
import Nuttall.DeficitICauchyLensEndpointBlock
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Physical straight collar labels on D's original native
collar. The same B inverse certificate identifies the forward
coordinate of every nearby point, with the actual chart
direction, parameter, and endpoint. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section

set_option autoImplicit false

private theorem cauchyAiryLensDirection_exp (side : Bool) :
    cauchyAiryLensDirection side =
      Complex.exp (((if side then 2*Real.pi/3 else -(2*Real.pi/3):ℝ):ℂ)*Complex.I) := by
  rw [cauchyAiryLensDirection_arg]
  simp [circleMap]

set_option maxHeartbeats 800000 in
/-- Real signed normal labels on the actual circle-to-turn
collar, away from the contour joins. Its local model angle is
fixed and its speed is the same native inverse-arclength jet. -/
theorem CauchyLensEndpointCollar.actual_native_conformal_banks
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ s : ℝ}
    {C : CauchyLensEndpointChart}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (P : CauchyLensEndpointCollar C ρ) (tipUpper right : Bool)
    (hZ : C.Z=D.Z) (hSide : P.side=endpointLensUpper tipUpper right)
    (hS : P.stop<S) (hs : s∈Icc 0 P.len)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let Θ : ℝ→ℝ := fun _ => if endpointLensUpper tipUpper right then 2*Real.pi/3 else -(2*Real.pi/3)
    let ω := Complex.exp (-(((Θ ((P.curveIndex s)^2):ℝ):ℂ)*Complex.I))
    let ε : ℝ := if tipUpper then -1 else 1
    let gap (τ t : ℝ) := rotatedPolarLipGap Θ (P.curveIndex s)
      (ω*L (openedLipPhysicalNormal (P.point s) (P.velocity s) (ε*τ) t-A))
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap 1 t)=
      (if right then some false else none)) ∧
    (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right (gap (-1) t)=
      (if right then none else some true)) := by
  intro Θ ω ε gap
  let rad := P.curveIndex
  let F (z : ℂ) := L (z-A)
  have hc := P.curveIndex_mem hs
  have hpos : 0<rad s := P.start_pos.trans_le hc.1
  have hsmall : rad s<S := hc.2.trans_lt hS
  let η (r : ℝ) := cauchyAiryLensDirection P.side*(r:ℂ)
  have hη (r : ℝ) (hr : 0≤r) (hR : r≤S) : η r∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right]
    simpa only [η,norm_mul,cauchyAiryLensDirection_unit,one_mul,Complex.norm_of_nonneg hr] using hR
  have hWin : P.point s ∈ ball A R := by
    rw [P.point_index,CauchyLensEndpointChart.point,hZ]
    exact (D.right _ (hη _ hpos.le hsmall.le)).1
  have hFD : HasDerivAt F (deriv L (P.point s-A)) (P.point s) := by
    have hp : P.point s-A∈ball (0:ℂ) R := by
      change dist (P.point s-A) 0<R
      rw [dist_zero_right,← dist_eq_norm]
      exact hWin
    have H := (hF _ hp).differentiableAt.hasDerivAt.comp (P.point s)
      ((hasDerivAt_id' (P.point s)).sub_const A)
    simpa only [F,Function.comp_def,mul_one,one_mul] using H
  let speed := ‖C.velocity P.side (rad s)‖⁻¹
  have hSpeed : 0<speed := inv_pos.mpr
    (norm_pos_iff.mpr (P.regular.regular _ (P.regular.compact_subset hc)))
  have hRad : HasDerivAt rad speed s := (P.regular.inverse_hasStrictDerivAt hs).hasDerivAt
  have hW : HasDerivAt P.point (P.velocity s) s :=
    P.finiteData.tangent s hs
  have hAng : HasDerivAt Θ 0 ((rad s)^2) := hasDerivAt_const _ _
  have hLocal : ∀ᶠ t in 𝓝 s, rad t∈Ioo 0 S :=
    hRad.continuousAt.tendsto.eventually (Ioo_mem_nhds hpos hsmall)
  have hModel : (fun t : ℝ => F (P.point t)) =ᶠ[𝓝 s]
      (fun t : ℝ => (rad t:ℂ)*Complex.exp (((Θ ((rad t)^2):ℝ):ℂ)*Complex.I)) := by
    filter_upwards [hLocal] with t ht
    change L (P.point t-A)=_
    rw [P.point_index,CauchyLensEndpointChart.point,hZ,(D.right _ (hη _ ht.1.le ht.2.le)).2]
    rw [cauchyAiryLensDirection_exp,hSide]
    exact mul_comm _ _
  exact endpointPolarLipRegion_eventually_upward_banks_of_native_radius tipUpper right
    hW hFD hRad hAng hSpeed hpos hModel

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.actual_native_conformal_banks
