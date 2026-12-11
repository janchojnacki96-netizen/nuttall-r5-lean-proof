import Nuttall.DeficitIEndpointConformalNativeRadius
import Nuttall.DeficitICauchyLensEndpointBlock
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Physical straight collar labels on the original native
collar. The chart formula, concrete arclength jets and signed
bank extraction are elaborated independently. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

noncomputable section
set_option autoImplicit false

def actualCollarConformalAngle (tipUpper right : Bool) : ℝ→ℝ :=
  fun _ => if endpointLensUpper tipUpper right then 2*Real.pi/3 else -(2*Real.pi/3)

def CauchyLensEndpointCollar.conformalPolarProbe
    {C : CauchyLensEndpointChart} {ρ : ℝ} (P : CauchyLensEndpointCollar C ρ)
    (A : ℂ) (L : ℂ→ℂ) (tipUpper right : Bool) (s τ t : ℝ) : ℝ :=
  let Θ := actualCollarConformalAngle tipUpper right
  let r := P.curveIndex s
  let ω := Complex.exp (-(((Θ (r^2):ℝ):ℂ)*Complex.I))
  let ε : ℝ := if tipUpper then -1 else 1
  rotatedPolarLipGap Θ r
    (ω*L (openedLipPhysicalNormal (P.point s) (P.velocity s) (ε*τ) t-A))

def CauchyLensEndpointCollar.ConformalPolarSides
    {C : CauchyLensEndpointChart} {ρ : ℝ} (P : CauchyLensEndpointCollar C ρ)
    (A : ℂ) (L : ℂ→ℂ) (tipUpper right : Bool) (s : ℝ) : Prop :=
  (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
    (P.conformalPolarProbe A L tipUpper right s 1 t)=(if right then some false else none)) ∧
  (∀ᶠ t in 𝓝[>] (0:ℝ), endpointPolarLipRegion tipUpper right
    (P.conformalPolarProbe A L tipUpper right s (-1) t)=(if right then none else some true))

private theorem cauchyAiryLensDirection_exp (side : Bool) :
    cauchyAiryLensDirection side =
      Complex.exp (((if side then 2*Real.pi/3 else -(2*Real.pi/3):ℝ):ℂ)*Complex.I) := by
  rw [cauchyAiryLensDirection_arg]
  simp [circleMap]

private def actualCollarModelCoordinate (side : Bool) (r : ℝ) : ℂ :=
  cauchyAiryLensDirection side*(r:ℂ)

private theorem actualCollarModel_mem_disk
    (side : Bool) {S r : ℝ} (hr : 0≤r) (hS : r≤S) :
    actualCollarModelCoordinate side r∈closedBall (0:ℂ) S := by
  rw [mem_closedBall,dist_zero_right]
  simpa only [actualCollarModelCoordinate,norm_mul,cauchyAiryLensDirection_unit,one_mul,
    Complex.norm_of_nonneg hr] using hS

set_option maxHeartbeats 350000 in
theorem CauchyLensEndpointCollar.native_forward_coordinate
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ t : ℝ} {C : CauchyLensEndpointChart}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (P : CauchyLensEndpointCollar C ρ) (tipUpper right : Bool)
    (hZ : C.Z=D.Z) (hSide : P.side=endpointLensUpper tipUpper right)
    (hr : 0≤P.curveIndex t) (hR : P.curveIndex t≤S) :
    P.point t∈ball A R ∧
      L (P.point t-A)=(P.curveIndex t:ℂ)*Complex.exp
        (((actualCollarConformalAngle tipUpper right ((P.curveIndex t)^2):ℝ):ℂ)*Complex.I) := by
  let r := P.curveIndex t
  have hl := actualCollarModel_mem_disk P.side hr hR
  obtain ⟨hImage,hForward⟩ := D.right (actualCollarModelCoordinate P.side r) hl
  have hp : P.point t=D.Z (actualCollarModelCoordinate P.side r) := by
    rw [P.point_index,CauchyLensEndpointChart.point,hZ] <;> rfl
  refine ⟨?_,?_⟩
  · rw [hp]
    exact hImage
  · rw [hp,hForward]
    change cauchyAiryLensDirection P.side*(r:ℂ)=
      (r:ℂ)*Complex.exp (((actualCollarConformalAngle tipUpper right (r^2):ℝ):ℂ)*Complex.I)
    rw [cauchyAiryLensDirection_exp,hSide]
    exact mul_comm _ _

private def collarNativeSpeed {C : CauchyLensEndpointChart} {ρ : ℝ}
    (P : CauchyLensEndpointCollar C ρ) (s : ℝ) : ℝ :=
  ‖C.velocity P.side (P.curveIndex s)‖⁻¹

private structure CollarNativeConformalReceipts
    {C : CauchyLensEndpointChart} {ρ : ℝ}
    (P : CauchyLensEndpointCollar C ρ) (A : ℂ) (L : ℂ→ℂ)
    (tipUpper right : Bool) (s : ℝ) : Prop where
  index_pos : 0<P.curveIndex s
  speed_pos : 0<collarNativeSpeed P s
  index_jet : HasDerivAt P.curveIndex (collarNativeSpeed P s) s
  point_jet : HasDerivAt P.point (P.velocity s) s
  chart_jet : HasDerivAt (fun z : ℂ => L (z-A))
    (deriv L (P.point s-A)) (P.point s)
  model_nhds : (fun t : ℝ => L (P.point t-A)) =ᶠ[𝓝 s]
    (fun t : ℝ => (P.curveIndex t:ℂ)*Complex.exp
      (((actualCollarConformalAngle tipUpper right ((P.curveIndex t)^2):ℝ):ℂ)*Complex.I))

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem collar_conformal_receipts
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ s : ℝ} {C : CauchyLensEndpointChart}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (P : CauchyLensEndpointCollar C ρ) (tipUpper right : Bool)
    (hZ : C.Z=D.Z) (hSide : P.side=endpointLensUpper tipUpper right)
    (hS : P.stop<S) (hs : s∈Icc 0 P.len)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    CollarNativeConformalReceipts P A L tipUpper right s := by
  have hc : P.curveIndex s∈Icc P.start P.stop := P.curveIndex_mem hs
  have hpos : 0<P.curveIndex s := P.start_pos.trans_le hc.1
  have hsmall : P.curveIndex s<S := hc.2.trans_lt hS
  have hImage : P.point s∈ball A R :=
    (CauchyLensEndpointCollar.native_forward_coordinate (t:=s) D P tipUpper right
      hZ hSide hpos.le hsmall.le).1
  have hFD : HasDerivAt (fun z : ℂ => L (z-A)) (deriv L (P.point s-A)) (P.point s) := by
    have hp : P.point s-A∈ball (0:ℂ) R := by
      change dist (P.point s-A) 0<R
      rw [dist_zero_right,← dist_eq_norm]
      exact hImage
    have H := (hF _ hp).differentiableAt.hasDerivAt.comp (P.point s)
      ((hasDerivAt_id' (P.point s)).sub_const A)
    simpa only [Function.comp_def,mul_one,one_mul] using H
  have hSpeed : 0<collarNativeSpeed P s := inv_pos.mpr
    (norm_pos_iff.mpr (P.regular.regular _ (P.regular.compact_subset hc)))
  have hRad : HasDerivAt P.curveIndex (collarNativeSpeed P s) s :=
    (P.regular.inverse_hasStrictDerivAt hs).hasDerivAt
  have hW : HasDerivAt P.point (P.velocity s) s := P.finiteData.tangent s hs
  refine ⟨hpos,hSpeed,hRad,hW,hFD,?_⟩
  have hLocal : ∀ᶠ t in 𝓝 s, P.curveIndex t∈Ioo 0 S :=
    hRad.continuousAt.tendsto.eventually (Ioo_mem_nhds hpos hsmall)
  filter_upwards [hLocal] with t ht
  exact (CauchyLensEndpointCollar.native_forward_coordinate (t:=t) D P tipUpper right
    hZ hSide ht.1.le ht.2.le).2

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
private theorem collar_conformal_banks_of_receipts
    {C : CauchyLensEndpointChart} {ρ : ℝ} (P : CauchyLensEndpointCollar C ρ)
    (A : ℂ) (L : ℂ→ℂ) (tipUpper right : Bool) (s : ℝ)
    (H : CollarNativeConformalReceipts P A L tipUpper right s) :
    P.ConformalPolarSides A L tipUpper right s := by
  let F (z : ℂ) := L (z-A)
  let Θ := actualCollarConformalAngle tipUpper right
  have hΘ : HasDerivAt Θ 0 ((P.curveIndex s)^2) := hasDerivAt_const _ _
  unfold CauchyLensEndpointCollar.ConformalPolarSides
  exact endpointPolarLipRegion_eventually_upward_banks_of_native_radius
    (F:=F) (W:=P.point) (rad:=P.curveIndex) (Θ:=Θ) (s:=s)
    (speed:=collarNativeSpeed P s) (β:=0) (v:=P.velocity s)
    (derF:=deriv L (P.point s-A)) tipUpper right
    H.point_jet H.chart_jet H.index_jet hΘ H.speed_pos H.index_pos H.model_nhds

/-- The same collar's literal ordinary normal labels, through
the pretyped forward and inverse arclength receipts. -/
theorem CauchyLensEndpointCollar.actual_native_conformal_banks
    {A : ℂ} {L : ℂ→ℂ} {R S dlo dhi K ρ s : ℝ}
    {C : CauchyLensEndpointChart}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K)
    (P : CauchyLensEndpointCollar C ρ) (tipUpper right : Bool)
    (hZ : C.Z=D.Z) (hSide : P.side=endpointLensUpper tipUpper right)
    (hS : P.stop<S) (hs : s∈Icc 0 P.len)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    P.ConformalPolarSides A L tipUpper right s :=
  collar_conformal_banks_of_receipts P A L tipUpper right s
    (collar_conformal_receipts D P tipUpper right hZ hSide hS hs hF)

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.native_forward_coordinate
#print axioms Nuttall.DeficitI.CauchyLensEndpointCollar.actual_native_conformal_banks
