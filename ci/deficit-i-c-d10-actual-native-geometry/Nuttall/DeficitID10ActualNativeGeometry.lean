import Nuttall.DeficitID10ActualOuterScales
import Nuttall.DeficitILensActualNativeEndpointFrameAndPhase
import Nuttall.DeficitICauchyActualFixedWindowBand
import Nuttall.DeficitICauchyActualStoppedGeometryAndMatrixWithAnchors

/-! Realize the stopped contour and its native matrix from the two
actual charts of one preallocated scale. No frame, radial start,
lower/upper anchor, middle band, or contact witness is an input.
The matrix estimate retains only constants selected before a saddle
or any coefficient. -/

namespace Nuttall.DeficitI
open Complex Metric Set Filter MeasureTheory
open scoped Topology
open AnalyticEndpointChart EndpointPositivity TruncatedDeformation CurvedRoot
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open LensCommonCollar LensEndpointActualLift LensHorizontalOverlap
open LensEndpointAngles LensPhysicalOrientation LensActualEndpointSupport LensGlobalBlend

noncomputable section
set_option autoImplicit false

abbrev d10FrameChart (p : PhaseParameterVector) (tip : Bool) :=
  supportChart p (sideSign tip)

abbrev d10FrameMap (p : PhaseParameterVector) (tip : Bool) (A : ℂ) (w : ℂ) :=
  d10FrameChart p tip (w-A)

abbrev d10FrameDeriv (p : PhaseParameterVector) (tip : Bool) (A : ℂ) (w : ℂ) :=
  deriv (d10FrameChart p tip) (w-A)

abbrev d10FrameSecond (p : PhaseParameterVector) (tip : Bool) (A : ℂ) (w : ℂ) :=
  deriv (deriv (d10FrameChart p tip)) (w-A)

/-- Data emitted by the verified physical frame theorem, retaining
the same analytic inverse and its two derivative charts. The already
selected frame supplies its own two collar starts. -/
structure D10PhysicalFrame (Q : Scales) (dlo dhi X : ℝ)
    (p : PhaseParameterVector) (ρ : ℝ) (tip : Bool) where
  E : CauchyLensEndpointAssemblyData
  D : PhysicalEndpointInverseCertificate E.chart.tip (d10FrameChart p tip) Q.R Q.S dlo dhi Q.K
  C : Chart Q E.chart.tip (d10FrameMap p tip E.chart.tip)
    (d10FrameDeriv p tip E.chart.tip) (d10FrameSecond p tip E.chart.tip) D.Z D.Z₁
    (sideSign tip)
  center : E.chart.tip = d8CircleCenter (p 0) (p 1) tip
  orientation : E.o = if tip then Complex.I else -Complex.I
  radius : E.ρ = ρ
  modelRadius : E.chart.R = Q.S
  linear : E.chart.linear = D.Z₁ 0
  Z_eq : E.chart.Z = D.Z
  W_eq : E.chart.W = D.Z₁
  frameCap : E.C = max 1 ((9/8:ℝ)*‖D.Z₁ 0‖*Q.C₁)
  collarStop : ∀ j, (E.collar j).stop = Q.C₁*ρ
  axisGraph : ∀ t ∈ Icc Q.t₀ Q.t₁,
    graphPoint (supportCut p X) (D.Z (-(t:ℂ))).im = D.Z (-(t:ℂ))
  axisCut : ∀ t ∈ Icc 0 Q.S, D.Z (-(t:ℂ)) ∈ curvedCut (p 1) (supportCut p X)
  slitPhase : ∀ l ∈ closedBall (0:ℂ) Q.S ∩ slitPlane,
    LensEndpointPhysicalSupport.physicalSupportPhase p X (D.Z l) = -(4/3:ℂ)*l^(3/2:ℂ)

  bank :
    ∀ right : Bool,
      let j := endpointLensUpper tip right
      let B := E.collar j
      0 < B.start ∧ B.start < Q.C₁*ρ ∧ B.start ≤ Q.S ∧ B.stop = Q.C₁*ρ ∧
      ‖D.Z (lensRay j B.start)-E.chart.tip‖ = ρ ∧
      B.point '' Icc 0 B.len = (fun t => D.Z (lensRay j t)) '' Icc B.start (Q.C₁*ρ) ∧
      (∀ t ∈ Icc 0 Q.S, t < B.start → ‖D.Z (lensRay j t)-E.chart.tip‖ < ρ) ∧
      (∀ t ∈ Icc 0 Q.S, B.start < t → ρ < ‖D.Z (lensRay j t)-E.chart.tip‖) ∧
      (∀ l ∈ modelSupport ρ Q.c₁ Q.C₁ B.start Q.upper j,
        D.Z l ∉ curvedCut (p 1) (supportCut p X) ∧
        LensEndpointPhysicalSupport.endpointSupportDecayConstant Q.V Q.c₁ Q.C₁*ρ^(3/2:ℝ) ≤
          (LensEndpointPhysicalSupport.physicalSupportPhase p X (D.Z l)).re ∧
        ∀ n : ℝ, 0 ≤ n →
          ‖Complex.exp ((-(n:ℝ):ℂ)*LensEndpointPhysicalSupport.physicalSupportPhase p X (D.Z l))‖ ≤
            Real.exp (-(n*LensEndpointPhysicalSupport.endpointSupportDecayConstant Q.V Q.c₁ Q.C₁*ρ^(3/2:ℝ))))

private theorem centered_chart_at
    {Q : Scales} {dlo dhi : ℝ} {p : PhaseParameterVector} {tip : Bool} {A : ℂ}
    (D : PhysicalEndpointInverseCertificate A (d10FrameChart p tip) Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A (d10FrameMap p tip A) (d10FrameDeriv p tip A)
      (d10FrameSecond p tip A) D.Z D.Z₁ (sideSign tip)) (B : ℂ) (hB : B=A) :
    ∃ D' : PhysicalEndpointInverseCertificate B (d10FrameChart p tip) Q.R Q.S dlo dhi Q.K,
      D'.Z = D.Z ∧ D'.Z₁ = D.Z₁ ∧
      Chart Q B (d10FrameMap p tip B) (d10FrameDeriv p tip B)
        (d10FrameSecond p tip B) D'.Z D'.Z₁ (sideSign tip) := by
  subst B
  exact ⟨D,rfl,rfl,C⟩

set_option maxHeartbeats 3900000 in
theorem exists_d10ActualPhysicalFrame_from_outerScales
    {C E₀ X rExtra ρ : ℝ} (A : D10ActualOuterScales C E₀ X rExtra)
    (hE : 0 ≤ E₀) (hX : RightAnchor C E₀ X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀) (tip : Bool)
    (hρ : ρ ∈ Ioc 0 A.rFix)
    (hShort : ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius A.Q.ρmax A.Q.C₁ A.dlo A.dhi A.Q.K)) :
    Nonempty (D10PhysicalFrame A.Q A.dlo A.dhi X p ρ tip) := by
  have hSign : sideSign tip = 1 ∨ sideSign tip = -1 := by cases tip <;> simp [sideSign]
  obtain ⟨D,DC,hAxis,Ray,⟨G,hG⟩,hLocal,hQ⟩ := A.charts hp (sideSign tip) hSign
  have hb : endpointBMin C E₀ ≤ p 1 := by
    simpa [parameterLower] using hp.1.1 (1:Fin 7)
  have hGuard := A.pair_radius ρ ⟨hρ.1,hρ.2.trans A.cap_pair⟩
  obtain ⟨E,hCap,hR,hLinear,hZ,hW,hTip,hRad,hOut,hCut,hSlit,hBank⟩ :=
    exists_actual_sameChart_endpoint_frame_and_phase A.Q tip hE hX hp hShort
      A.dlo_pos A.dhi_pos A.rLift_pos A.C_small A.C_large A.V_eq A.depth_lo
      (A.depth_box.trans hb) A.depth_inward A.t₁_lt_T A.depth_lift hGuard.2 D DC Ray G hG hLocal hQ
  obtain ⟨D',hZ',hZ₁',DC'⟩ := centered_chart_at (p:=p) (tip:=tip) D DC E.chart.tip hTip
  have hCenter : E.chart.tip = d8CircleCenter (p 0) (p 1) tip := by
    rw [hTip]
    cases tip <;> simp [supportTip,endpointPoint,d8CircleCenter,cauchyD8CircleCenter,sideSign]
  have hOrient : E.o = if tip then Complex.I else -Complex.I := by
    rw [hOut]
    cases tip <;> simp [sideSign]
  have hStop (j : Bool) : (E.collar j).stop = A.Q.C₁*ρ := by
    have hh : endpointLensUpper tip (endpointLensUpper tip j) = j := by
      cases tip <;> cases j <;> rfl
    simpa only [hh] using (hBank (endpointLensUpper tip j)).2.2.2.1
  have hAxisCut (t : ℝ) (ht : t ∈ Icc 0 A.Q.S) : D'.Z (-(t:ℂ)) ∈ curvedCut (p 1) (supportCut p X) := by
    rw [hZ']
    have hz : (-(t:ℂ)) ∈ closedBall (0:ℂ) A.Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1]
      exact ht.2
    exact (hCut _ hz).mpr ⟨t,ht,rfl⟩
  exact ⟨⟨E,D',DC',hCenter,hOrient,hRad,hR,hLinear.trans (congrFun hZ₁' 0).symm,
    hZ.trans hZ'.symm,hW.trans hZ₁'.symm,by rw [hZ₁']; exact hCap,hStop,
    by rw [hZ']; exact hAxis,hAxisCut,by rw [hZ']; exact hSlit,?_⟩⟩
  rw [hZ',hTip]
  exact hBank

/-- The actual band/window lengths use the same fixed R₀ budget
as the matrix producer. These constants are deliberately not fields
on a realized saddle or on a coefficient-specific W. -/
def d10NativeMiddleSpeed (Q : Scales) (R₀ speed : ℝ) (k : Option Bool) : ℝ :=
  let w := d8AxisFixedWidth Q
  let β := max (Q.c₁/Q.m) 1
  let Bvel := Q.U/Q.m
  let BP := Bvel+(2/w)*((1+β)*R₀)
  if k = none then speed else BP+1

def d10NativeCountConstant (Q : Scales) (R₀ dlo dhi count : ℝ) : ℝ :=
  let w := d8AxisFixedWidth Q
  let β := max (Q.c₁/Q.m) 1
  let Bvel := Q.U/Q.m
  let BP := Bvel+(2/w)*((1+β)*R₀)
  let KP := Q.K*(1+Bvel^2)/Q.m+(4/w)*(2*Bvel)+(15/w^2)*((1+β)*R₀)
  let TB := d8LensTurnSpeedCap dlo*d8LensSubdivisionRadiusWeight dlo dhi Q.K Q.S+1
  let PB := Q.S/2+(d8LensTurnSpeedCap dlo*Q.S)*d8LensSubdivisionRadiusWeight dlo dhi Q.K Q.S
  let SB := R₀+((BP+1)*(3*w))*max ((2*KP/(1:ℝ)^2)*R₀) 1
  (54+4*TB)*R₀+4*(PB/Q.C₁)+4*SB+2*count

abbrev d10NativeFixedEdge (Q : Scales) (Z : Bool→ℂ→ℂ) (tip : Bool) : ℝ :=
  (if tip then ((d8ConjugateChartFn (Z true)) (-(Q.t₀:ℂ))).im else
    (Z false (-(Q.t₀:ℂ))).im)

abbrev d10NativeFixedStart (Q : Scales) (Z : Bool→ℂ→ℂ) (tip : Bool) : ℝ :=
  d10NativeFixedEdge Q Z tip+d8AxisFixedWidth Q

abbrev d10NativeFixedEnd (Q : Scales) (Z : Bool→ℂ→ℂ) (tip : Bool) : ℝ :=
  d10NativeFixedEdge Q Z tip+4*d8AxisFixedWidth Q

abbrev d10NativeLowerGraph (Q : Scales) (Z : Bool→ℂ→ℂ) (ρ : ℝ) (χ : ℝ→ℝ) (right : Bool) :=
  joinedPhysical (d10NativeFixedStart Q Z false) (d10NativeFixedEnd Q Z false)
    (d10NativeFixedEdge Q Z false+2*d8AxisFixedWidth Q) (d8AxisFixedWidth Q) ρ right χ
    (d8ActualOldHorizontalBank Q (Z false) false right ρ)

abbrev d10NativeUpperGraph (Q : Scales) (Z : Bool→ℂ→ℂ) (ρ : ℝ) (χ : ℝ→ℝ) (right : Bool) (y : ℝ) :=
  joinedPhysical (d10NativeFixedStart Q Z true) (d10NativeFixedEnd Q Z true)
    (d10NativeFixedEdge Q Z true+2*d8AxisFixedWidth Q) (d8AxisFixedWidth Q) ρ right (fun u => χ (-u))
    (fun u => d8ActualOldHorizontalBank Q (Z true) true right ρ (-u)) (-y)

abbrev d10NativeCenterGraph (ρ : ℝ) (χ : ℝ→ℝ) (right : Bool) (y : ℝ) :=
  χ y+sideSign right*ρ

/-- Chosen once at the realized saddle, before any candidate null
vector. All fields are on the same E/M/R, with lower and upper
charts explicitly indexed by the true physical tips. -/
structure D10ActualNativeGeometry (Q : Scales) (dlo dhi X ρ R₀ speed count : ℝ)
    (p : PhaseParameterVector) (circle : Bool→ℝ) where
  frame : ∀ tip, D10PhysicalFrame Q dlo dhi X p ρ tip
  N : Bool → D8StoppedLipParent → CauchyAnalyticSource
  R : D8StoppedArcRefinement N
  Lip : Bool→Set ℂ
  lip_eq : ∀ bank, Lip bank =
    (d8StoppedCollarCarrier (fun t => (frame t).E) false bank ∪
     d8StoppedCollarCarrier (fun t => (frame t).E) true bank) ∪ ⋃ j, (N bank j).closedSource
  stopL : Bool→ℝ
  stopU : Bool→ℝ
  stops : ∀ right, stopL right ∈ Ioo Q.lower Q.upper ∧ stopU right ∈ Ioo Q.lower Q.upper
  stopLower : ∀ right, 2*(Q.C₁*ρ) ≤ stopL right ∧ 2*(Q.C₁*ρ) ≤ stopU right
  labels :
    let Z := fun t => (frame t).D.Z
    let χ := supportCut p X
    ∀ right, D8StoppedLipLabelCarriers (N right) (Z false) (Z true) ρ Q.c₁ Q.C₁
      (stopL right) (stopU right) (endpointLensUpper false right) (endpointLensUpper true right)
      (d10NativeLowerGraph Q Z ρ χ right) (d10NativeCenterGraph ρ χ right)
      (d10NativeUpperGraph Q Z ρ χ right)
      (d10NativeFixedStart Q Z false) (d10NativeFixedEnd Q Z false)
      (-d10NativeFixedEnd Q Z true) (-d10NativeFixedStart Q Z true)
  seams :
    let Z := fun t => (frame t).D.Z
    let χ := supportCut p X
    ∀ right,
      Z false (lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) (stopL right)) =
        graphPoint (d10NativeLowerGraph Q Z ρ χ right) (d10NativeFixedStart Q Z false) ∧
      Z true (lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) (stopU right)) =
        graphPoint (d10NativeUpperGraph Q Z ρ χ right) (-d10NativeFixedStart Q Z true)
  heights :
    let Z := fun t => (frame t).D.Z
    let χ := supportCut p X
    let lL := d10NativeFixedStart Q Z false
    let rL := d10NativeFixedEnd Q Z false
    let lU := d10NativeFixedStart Q Z true
    let rU := d10NativeFixedEnd Q Z true
    ∀ bank (k : Option Bool), CauchyPhysicalGraphHeightBudget (R bank (.inr k)).parentPoint
      (d8MiddleGraphFn (d10NativeLowerGraph Q Z ρ χ bank) (d10NativeCenterGraph ρ χ bank)
        (d10NativeUpperGraph Q Z ρ χ bank) k)
      (R bank (.inr k)).parentLength (d8MiddleLower lL rL (-rU) k)
      (d8MiddleUpper rL (-rU) (-lU) k) (d10NativeMiddleSpeed Q R₀ speed k)
  radial : ∀ bank par : Bool,
    (R bank (.inl (false,par))).StoppedRadialLiteral (frame false).D (endpointLensUpper false bank) par
      ρ Q.c₁ Q.C₁ (stopL bank) ∧
    (R bank (.inl (true,par))).StoppedRadialLiteral (frame true).D (endpointLensUpper true bank) par
      ρ Q.c₁ Q.C₁ (stopU bank)
  shortMiddle : ∀ bank (k : Option Bool), 0 ≤ (R bank (.inr k)).length ∧ (R bank (.inr k)).length ≤ ρ
  contact : Set ℂ
  contact_finite : (CauchyPhysicalNativeCells.contactNodes
    (d8StoppedArcParents (fun t => (frame t).E) N R) contact).Finite
  normal :
    let E := fun t => (frame t).E
    let RR := d8StoppedArcParents E N R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let ε := d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)
    let carrier := (⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ right, Lip right)
    ∀ i : CauchyPhysicalNativeCells.Index RR,
      ∀ᵐ s ∂volume.restrict (A i).support,
        (A i).point s ∈ carrier \ CauchyPhysicalNativeCells.contactNodes RR contact ∧
        ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ᶠ h in 𝓝[>] (0:ℝ),
          (A i).point s+((((ε i.1*τ)*h:ℝ):ℂ)*I)*(A i).tangent s ∉ carrier
  parentContacts :
    let E := fun t => (frame t).E
    ∃ NP : Set ℂ, NP.Finite ∧
      ∀ i j, i ≠ j → (d8StoppedContourSource E N i).closedSource ∩
        (d8StoppedContourSource E N j).closedSource ⊆ NP
  anchors :
    let RR := d8StoppedArcParents (fun t => (frame t).E) N R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    ∀ i j : CauchyPhysicalNativeCells.Index RR, i ≠ j →
      ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s ∉ (A j).closedSource
  count_bound : (Fintype.card (CauchyPhysicalNativeCells.Index
    (d8StoppedArcParents (fun t => (frame t).E) N R)) : ℝ) ≤ d10NativeCountConstant Q R₀ dlo dhi count/ρ
  matrix :
    ∃ T, D8StoppedArcMatrixCertificate (fun t => (frame t).E) N R circle
      (fun _ => d8StoppedLipParent_direction)
      ((d10NativeCountConstant Q R₀ dlo dhi count)^2 *
        d8ActualEntryCap Q dlo dhi (d10NativeMiddleSpeed Q R₀ speed) * (ρ^2)⁻¹) T

set_option maxHeartbeats 6500000 in
theorem exists_d10ActualNativeGeometry_from_outerScales
    {C E₀ X rExtra ρ R₀ : ℝ} (S : D10ActualOuterScales C E₀ X rExtra)
    (hE : 0 ≤ E₀) (hX : RightAnchor C E₀ X) (hR₀ : 0 < R₀)
    (UC : D8CentralNativeUniformData C E₀ X R₀)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E₀)
    (hρ : ρ ∈ Ioc 0 S.rFix) (hρR₀ : ρ≤R₀)
    (hShort : ρ ∈ Ioc 0 (d8NativeEndpoint_shortRadius S.Q.ρmax S.Q.C₁ S.dlo S.dhi S.Q.K))
    (circle : Bool→ℝ) (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1) :
    Nonempty (D10ActualNativeGeometry S.Q S.dlo S.dhi X ρ R₀ UC.speedCap UC.countCap p circle) := by
  let H (tip : Bool) : D10PhysicalFrame S.Q S.dlo S.dhi X p ρ tip :=
    Classical.choice (exists_d10ActualPhysicalFrame_from_outerScales S hE hX hp tip hρ hShort)
  let E (tip : Bool) := (H tip).E
  let Q := S.Q
  let DU := (H true).D
  let DL := (H false).D
  have hA : (E true).chart.tip.im = p 1 := by
    change (H true).E.chart.tip.im = p 1
    exact congrArg Complex.im (H true).center
  have hB : (E false).chart.tip.im = -(p 1) := by
    change (H false).E.chart.tip.im = -(p 1)
    exact congrArg Complex.im (H false).center
  have hρOp : ρ ∈ Ioc 0 (d8OperatorRhoMax Q) := ⟨hρ.1,hρ.2.trans S.cap_operator⟩
  have hb : endpointBMin C E₀ ≤ p 1 := by
    simpa [parameterLower] using hp.1.1 (1:Fin 7)
  have hDepth : Q.V*Q.S ≤ p 1 := S.depth_lo.trans (S.depth_box.trans hb)
  obtain ⟨hLower,hUpper,hBand⟩ := d8ActualFixedWindow_axis_anchors_and_middle_band
    (H true).C (H false).C hA hB
  have hoU : (E true).o = I := (H true).orientation
  have hoL : (E false).o = -I := (H false).orientation
  obtain ⟨stopL,stopU,M,R,N,hLip,hStops,hLabels,hSeams,hN,hNormal,hParent,
      hAnch,hCount,hRad,hLengths,hStopLo,hHeights,hMatrix⟩ :=
    d8ActualStoppedContour_nativeGeometryAndMatrixWithAnchorsAndBudgets hE hX hR₀ UC hp E DU DL
      (H true).C (H false).C (H true).center (H false).center hoU hoL
      (H true).linear (H false).linear (H true).frameCap (H false).frameCap
      (H true).Z_eq (H false).Z_eq (H true).radius (H false).radius
      (H true).collarStop (H false).collarStop hDepth hLower hUpper hρOp hρR₀
      S.dlo_pos S.dhi_pos S.C_small S.C_large circle hCircle (H false).axisGraph (H true).axisGraph hBand
  let Z := fun t => (H t).D.Z
  let χ := supportCut p X
  let lL := d10NativeFixedStart Q Z false
  let lU := d10NativeFixedStart Q Z true
  let sL := fun right => ((E false).collar (endpointLensUpper false right)).start
  let sU := fun right => ((E true).collar (endpointLensUpper true right)).start
  let lower := fun right => Z false ∘ lensTransition ρ Q.c₁ Q.C₁ (endpointLensUpper false right)
  let upper := fun right => Z true ∘ lensTransition ρ Q.c₁ Q.C₁ (endpointLensUpper true right)
  let g := fun right => d8LipMiddleAbscissa (d10NativeFixedEnd Q Z false) (-d10NativeFixedEnd Q Z true)
    (d10NativeLowerGraph Q Z ρ χ right) (d10NativeCenterGraph ρ χ right)
    (d10NativeUpperGraph Q Z ρ χ right)
  let Lip := fun right => openedLipWalk (lower right) (graphPoint (g right)) (upper right)
    (sL right) (stopL right) lL (-lU) (sU right) (stopU right) ''
      Icc 0 ((stopL right-sL right)+((-lU)-lL)+(stopU right-sU right))
  refine ⟨{ frame := H, N := M, R := R, Lip := Lip, lip_eq := hLip,
    stopL := stopL, stopU := stopU, stops := hStops, stopLower := hStopLo,
    labels := hLabels, seams := hSeams, heights := hHeights, radial := hRad,
    shortMiddle := hLengths, contact := N, contact_finite := hN, normal := hNormal,
    parentContacts := hParent, anchors := hAnch, count_bound := hCount, matrix := hMatrix }⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_d10ActualPhysicalFrame_from_outerScales
#print axioms Nuttall.DeficitI.exists_d10ActualNativeGeometry_from_outerScales
