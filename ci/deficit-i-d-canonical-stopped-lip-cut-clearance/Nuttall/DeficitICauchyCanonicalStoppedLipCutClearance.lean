import Nuttall.DeficitICauchyActualNestedModelCutClearance
import Nuttall.DeficitICauchyActualStoppedMiddleStrictGap
import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts
import Nuttall.DeficitICauchyActualIndexedLipModelCarrier

/-! Canonical hLipCut on one actual labelled stopped bank. The nested
coordinates retain the same inverse chart, with the larger inward T
and smaller common Q.S, and the middle is the physical H selector's
own literal joined graph. No new auxiliary lip is introduced. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open AnalyticEndpointChart CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensCommonCollar LensEndpointActualLift LensActualEndpointSupport
open LensHorizontalOverlap LensPhysicalOrientation LensGlobalBlend

noncomputable section
set_option autoImplicit false

/-- These two receipts are already exported on the same inverse by
`exists_uniform_same_Q_actual_endpoint_charts`. In particular, the
first-order real graph is not chosen again. -/
structure D8SameNestedEndpointCutData
    (p : PhaseParameterVector) (σ : ℝ) (q : Scales) (dlo dhi T mx Acc rLift : ℝ)
    (D : PhysicalEndpointInverseCertificate (supportTip p σ) (supportChart p σ) q.R q.S dlo dhi q.K) : Prop where
  graph : ∃ G : PhysicalInwardGraphCertificate
    (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
    (supportTip p σ) σ T mx q.my ((8/9:ℝ)*dlo)⁻¹ Acc,
    ∀ y∈Icc 0 (q.my*(T/2)),
      supportChart p σ (D.Z (-(G.index y:ℂ))-supportTip p σ)= -(G.index y:ℂ)
  lift : ∀ v∈ball (0:ℂ) rLift, AnalyticAt ℂ (supportPhase p σ) v ∧
    coverL (supportH p σ) (supportKappa σ) v^3= -(3/4:ℂ)*supportPhase p σ v

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem d8CanonicalStoppedNativeLip_disjoint_curvedCut
    {C E₀ X : ℝ} (hE₀ : 0≤E₀) (hX : RightAnchor C E₀ X)
    {p : PhaseParameterVector} (hp : p∈saddleParamDomain C E₀)
    (q : Scales) (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    {dlo dhi T mx Acc rLift depth ρ : ℝ}
    (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
      (supportTip p (if tip then 1 else -1)) (supportChart p (if tip then 1 else -1))
      q.R q.S dlo dhi q.K)
    (hD : ∀ tip : Bool, D8SameNestedEndpointCutData p (if tip then 1 else -1)
      q dlo dhi T mx Acc rLift (D tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (F F₁ F₂ : Bool→ℂ→ℂ)
    (ChartE : ∀ tip : Bool, Chart q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (D tip).Z₁ (if tip then 1 else -1))
    (hdlo : 0<dlo) (hrLift : 0<rLift) (hV : q.V=((8/9:ℝ)*dlo)⁻¹)
    (hDepth : q.V*q.S≤depth) (hDepthB : depth≤p 1) (hDepthG : depth≤q.my*(T/2))
    (hDepthLift : depth≤rLift^2/(2*(1+q.V/q.my)))
    (hρ : ρ∈Ioc 0 q.ρmax) (hSmall : 2*q.c₁≤q.C₁)
    (bank : Bool) (stopL stopU : ℝ)
    (hEndL : stopL∈Ioo q.lower q.upper ∧ 2*(q.C₁*ρ)<stopL)
    (hEndU : stopU∈Ioo q.lower q.upper ∧ 2*(q.C₁*ρ)<stopU)
    (hStopL : ((E false).collar (endpointLensUpper false bank)).stop=q.C₁*ρ)
    (hStopU : ((E true).collar (endpointLensUpper true bank)).stop=q.C₁*ρ) :
    let χ := supportCut p X
    let w := d8AxisFixedWidth q
    let yL := ((E false).chart.Z (-(q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn (E true).chart.Z) (-(q.t₀:ℂ))).im
    let lL := yL+w
    let rL := yL+4*w
    let lU := yU+w
    let rU := yU+4*w
    let gL := joinedPhysical lL rL (yL+2*w) w ρ bank χ
      (d8ActualOldHorizontalBank q (E false).chart.Z false bank ρ)
    let gU := fun y : ℝ => joinedPhysical lU rU (yU+2*w) w ρ bank
      (fun t => χ (-t)) (fun t => d8ActualOldHorizontalBank q (E true).chart.Z true bank ρ (-t)) (-y)
    let c := fun y : ℝ => χ y+sideSign bank*ρ
    (∀ tip, ∀ t∈Icc q.t₀ q.t₁,
      graphPoint χ ((E tip).chart.Z (-(t:ℂ))).im=(E tip).chart.Z (-(t:ℂ))) →
    D8StoppedLipLabelCarriers (M bank) (D false).Z (D true).Z ρ q.c₁ q.C₁ stopL stopU
      (endpointLensUpper false bank) (endpointLensUpper true bank) gL c gU lL rL (-rU) (-lU) →
    D8LipMiddleData gL c gU lL rL (-rU) (-lU) →
    Disjoint (d8StoppedNativeBankCarrier E M bank) (curvedCut (p 1) χ) := by
  intro χ w yL yU lL rL lU rU gL gU c hχ hLabel hMiddle
  let j := fun tip => endpointLensUpper tip bank
  let start := fun tip => ((E tip).collar (j tip)).start
  have hC₁ : 0<q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hSup : q.upper<q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hNested : ((8/9:ℝ)*dlo)⁻¹*q.S≤depth := by rw [←hV]; exact hDepth
  have hLiftDepth : depth≤rLift^2/(2*(1+((8/9:ℝ)*dlo)⁻¹/q.my)) := by
    rw [←hV]
    exact hDepthLift
  have hCut (tip : Bool) (stop : ℝ) (hs : 2*(q.C₁*ρ)≤stop)
      (he : stop≤q.S) (hStart : start tip≤q.C₁*ρ) :
      Disjoint ((D tip).Z '' modelSupport ρ q.c₁ q.C₁ (start tip) stop (j tip))
        (curvedCut (p 1) χ) := by
    obtain ⟨Gc,hInv⟩ := (hD tip).graph
    have hSign : (if tip then (1:ℝ) else -1)=1 ∨ (if tip then (1:ℝ) else -1)= -1 := by
      cases tip <;> simp
    exact d8ActualNestedEndpointModelSupport_disjoint_cut hE₀ hX hp hSign hS hdlo q.my_pos hrLift
      hDepthB hDepthG hNested hLiftDepth (D tip) Gc hInv (hD tip).lift (j tip)
      hρ.1 q.c₁_pos hC₁ hSmall ((E tip).collar (j tip)).start_pos hStart hs he
  have hSL : start false≤q.C₁*ρ := by
    have H := ((E false).collar (j false)).regular.ordered
    rwa [hStopL] at H
  have hSU : start true≤q.C₁*ρ := by
    have H := ((E true).collar (j true)).regular.ordered
    rwa [hStopU] at H
  have hCarrier := hLabel.physical_lip_union_eq_model_middle (right:=bank) hMiddle E (hZ false) (hZ true)
    hStopL hStopU
  have hL := hCut false stopL hEndL.2.le (hEndL.1.2.trans hSup).le hSL
  have hU := hCut true stopU hEndU.2.le (hEndU.1.2.trans hSup).le hSU
  refine d8StoppedNativeBankCarrier_disjoint_cut_of_model_middle E M bank hCarrier hL hU ?_
  intro y hy
  have hy' : y∈Icc (d8ActualStoppedLensSeam E q false) (d8ActualStoppedLensSeam E q true) := by
    refine ⟨hy.1,?_⟩
    have H : y≤ -(yU+w) := hy.2
    change y≤ -yU-w
    linarith only [H]
  have hGap := d8ActualStoppedMiddle_strict_bank_offset E q F F₁ F₂ (fun tip => (D tip).Z₁)
    hρ (ChartE false) (ChartE true) hχ bank hy'
  change 0<sideSign bank*(d8LipMiddleAbscissa rL (-rU) gL c gU y-χ y) at hGap
  apply lt_or_gt_of_ne
  intro hEq
  rw [hEq,sub_self,mul_zero] at hGap
  exact (lt_irrefl (0:ℝ)) hGap

end
end Nuttall.DeficitI
