import Nuttall.DeficitID10ActualWronskianFromSameWSquareBands
import Nuttall.DeficitIActualStoppedHGrowingSquareBandReceiptsOfSamePhysicalW
import Nuttall.DeficitID10NativeLiteralCauchyIntegrability

namespace Nuttall.DeficitI.D10ActualStoppedContour
open Complex Set Filter Metric MeasureTheory LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube EndpointPositivity SzegoInfinity RightStripGlobalGraph
open RightStripBoundary RightStripGlobalGraphEnds OuterPhysicalPrefactor
open Airy Airy.Saddle
open scoped Topology Interval BigOperators Matrix ComplexConjugate
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
/-- The actual growing-band constructor supplies the same-W packet for the
physical pointwise D10 theorem. The native physical and calendar data remain
explicit, but neither a band packet nor a Cauchy representation is assumed. -/
theorem wronskian_ne_zero_of_same_W_actual_growing_bands
    (C₀ E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ rCircle>0, ∀ (G₀ : D10ActualStoppedContour)
    (hCircle : ∀ tip, (G₀.E tip).ρ ≤ rCircle)
    (F₁ F₂ Lchart : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ Xr δ Kmax M L : ℝ}
    {χ χ₂ : ℝ→ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : G₀.Q.V*G₀.Q.S≤b) (hρb : ρ<b) (hLeft : a<χ 0-ρ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hTip : ∀ t : Bool, (G₀.E t).chart.tip=cartPoint a (if t then b else -b))
    (hρE : ∀ t, (G₀.E t).ρ=ρ)
    {dlo dhi : ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (G₀.E t).chart.tip
      (Lchart t) G₀.Q.R G₀.Q.S dlo dhi G₀.Q.K)
    (C : ∀ t : Bool, Chart G₀.Q (G₀.E t).chart.tip (G₀.F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (sideSign t))
    (hZ : ∀ t : Bool, (G₀.E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (G₀.E t).chart.R=G₀.Q.S)
    (hCut : ∀ t : Bool, G₀.Q.C₁*(G₀.E t).ρ<G₀.Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(G₀.E t).chart.R) (G₀.E t).chart.R ∧
      ((G₀.E t).chart.velocity k s).im≠0)
    (hSmall : 2*G₀.Q.c₁≤G₀.Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 G₀.Q.S → (G₀.E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hF : ∀ tip z, G₀.F tip z=Lchart tip (z-(G₀.E tip).chart.tip))
    (hFrames : Disjoint (G₀.E true).closedEnvelope (G₀.E false).closedEnvelope)
    (hdhi : 0<dhi) (hC₁ : 2*dhi≤G₀.Q.C₁)
    (hLipCut : ∀ bank, Disjoint (d8StoppedNativeBankCarrier G₀.E G₀.N bank) (curvedCut b χ))
    (hLipRad : ∀ bank tip z, z∈d8StoppedNativeBankCarrier G₀.E G₀.N bank →
      (G₀.E tip).ρ≤‖z-(G₀.E tip).chart.tip‖)
    (hEvenClosed : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (Xgeom : ℝ)
    (hCenter : ∀ tip, (G₀.E tip).chart.tip.re+max G₀.Q.R (G₀.E tip).ρ≤Xgeom)
    (hRail : ∀ y∈Icc (d8ActualStoppedLensSeam G₀.E G₀.Q false)
      (d8ActualStoppedLensSeam G₀.E G₀.Q true),
      d8ActualStoppedLensMiddleAbscissa G₀.E G₀.Q ρ χ true y≤Xgeom)
    (hLipC : ∀ bank, IsCompact (G₀.Lip bank))
    {P₀ : PhaseParameterVector} (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP₀ : P₀∈saddleParamDomain C₀ E₀) (haP : a=P₀ 0) (hbP : b=P₀ 1)
    (huP : u=P₀ 2) (hhP : h=P₀ 3) (hRP : R=P₀ 4) (hlamP : lam=P₀ 5)
    (hχ : χ=closedZeroCoordinate (P₀ 0) (P₀ 1) (P₀ 2) (P₀ 3) (P₀ 4) (P₀ 5) (P₀ 6) Xr)
    (hρmax : ρ∈Ioc 0 G₀.Q.ρmax) (hρR : ρ≤G₀.Q.R) (hρS : G₀.Q.U*ρ≤G₀.Q.S)
    (hM : max 1 (max (G₀.Q.V*(2*G₀.Q.C₁)) (G₀.Q.c₁/G₀.Q.m))<M)
    (hPad : G₀.Q.V*(G₀.Q.c₁*ρ)≤d8AxisFixedWidth G₀.Q) (hWidth : G₀.Q.c₁*ρ≤(G₀.Q.t₁-G₀.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam G₀.E G₀.Q false≤d8ActualStoppedLensSeam G₀.E G₀.Q true)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y) (hδ : 0<δ) (hL : 0≤L)
    (hp : 0<p)
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ tip right, let s := stop tip right
      2*(G₀.Q.C₁*ρ) ≤ s ∧ s ≤ G₀.Q.S ∧
      ((D tip).Z (lensHorizontal (G₀.Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam G₀.E G₀.Q tip)
    (hCollar : ∀ t right, ((G₀.E t).collar (endpointLensUpper t right)).stop = G₀.Q.C₁*ρ)
    (gL graphC gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (G₀.N right) (G₀.E false).chart.Z (G₀.E true).chart.Z
      ρ G₀.Q.c₁ G₀.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (graphC right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (G : ∀ right, D8LipMiddleData (gL right) (graphC right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    (hχCont : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (htModel : ∀ t j, ∀ z∈modelSupport ρ G₀.Q.c₁ G₀.Q.C₁
      ((G₀.E t).collar (endpointLensUpper t j)).start (stop t j) (endpointLensUpper t j),
      (G₀.E t).chart.Z z ∈ physicalCutTube (curvedCut b χ) (M*ρ))
    (htMiddle : ∀ j, ∀ z∈graphPoint (d8LipMiddleAbscissa (rL j) (u₀ j) (gL j) (graphC j) (gU j)) '' Icc (lL j) (u₁ j),
      z ∈ physicalCutTube (curvedCut b χ) (M*ρ))
    (hTipsSep : ∀ tip, 2*b≤‖(G₀.E tip).chart.tip-(G₀.E (!tip)).chart.tip‖)
    (hTiny : G₀.Q.V*(2*(G₀.Q.C₁*ρ))<G₀.Q.my*G₀.Q.t₀) (hTurn : 2*(G₀.Q.C₁*ρ)≤G₀.Q.S)
   (hWidthR : G₀.Q.c₁*ρ≤(G₀.Q.t₁-G₀.Q.t₀)/2)
    (hρRstrict : ρ<G₀.Q.R) (hWidthStrict : ρ<d8AxisFixedWidth G₀.Q)
    (hLower : (G₀.E false).chart.tip.im ≤ ((G₀.E false).chart.Z (-(G₀.Q.t₀:ℂ))).im)
    (hUpper : ((G₀.E true).chart.Z (-(G₀.Q.t₀:ℂ))).im ≤ (G₀.E true).chart.tip.im)
    (hUC : G₀.Q.U<G₀.Q.C₁) (hCutρ : G₀.Q.C₁*ρ≤G₀.Q.S)
    (hMiddleGraph : ∀ right, d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (graphC right) (gU right)=
      d8ActualStoppedLensMiddleAbscissa G₀.E G₀.Q ρ χ right)
    (hMiddleEnds : ∀ right, lL right=d8ActualStoppedLensSeam G₀.E G₀.Q false ∧
      u₁ right=d8ActualStoppedLensSeam G₀.E G₀.Q true)
    (hCBox : C₀=9/4-2*Real.log 2)
    (hq₁ : 1<q)
    (hU₇ : ∀ _tip : Bool, G₀.Q.U=(10/9:ℝ)*dhi)
    (hR₂ : 2*ρ≤G₀.Q.R) (hS₂ : G₀.Q.U*(2*ρ)≤G₀.Q.S) (hρ₁ : 2*ρ≤1)
    (hCutQ : G₀.Q.C₁*ρ<G₀.Q.S) (hKSmall : G₀.Q.K*(2*ρ)≤G₀.Q.V⁻¹/8)
    (hReflect : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l))
    {μ dloU dhiU dloL dhiL : ℝ} {Lu Ll : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) Lu G₀.Q.R G₀.Q.S dloU dhiU G₀.Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Ll G₀.Q.R G₀.Q.S dloL dhiL G₀.Q.K)
    (CU : Chart G₀.Q (cartPoint a b) (G₀.F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart G₀.Q (cartPoint a (-b)) (G₀.F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInv : ∀ z∈ball (0:ℂ) G₀.Q.S, DL.Z (conj z)=conj (DU.Z z))
    (hSameU : (D true).Z=DU.Z) (hSameL : (D false).Z=DL.Z)
    (hFU : G₀.F true=fun z => Lu (z-cartPoint a b))
    (hdhiU : 0<dhiU) (hμ : 0<μ) (hOutAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re)
    (hOutSmall : G₀.Q.K*(2*ρ)<μ/G₀.Q.V)
    (hKSingle : ∀ t : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if t then b else -b)‖=ρ}={v})
    (hMiddle : ∀ y∈Ioo (d8ActualStoppedLensSeam G₀.E G₀.Q false) (d8ActualStoppedLensSeam G₀.E G₀.Q true),
      let g := d8ActualStoppedLensMiddleAbscissa G₀.E G₀.Q ρ χ
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
        g false y<χ y ∧ χ y<g true y)
    (exit : Bool→Option Bool→ℝ)
    (hTipsY : -b∈marks ∧ b∈marks)
    (hTipY : ∀ t, (G₀.E t).chart.tip.im∈marks)
    (hEndpointY : actualEndpointProfileEndpointHeights G₀.E G₀.Q.C₁ ρ G₀.Q.c₁ stop ⊆ (marks:Set ℝ))
    (hCircleY : ∀ t, (G₀.E t).chart.tip.im-ρ∈marks ∧ (G₀.E t).chart.tip.im+ρ∈marks)
    (hRayY : ∀ t, ((G₀.E t).outRay 0).im∈marks)
    (hSeamY : ∀ t, d8ActualStoppedLensSeam G₀.E G₀.Q t∈marks),
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := G₀.H q p a b u h R lam d ε ρ χ ell
    let A := d10StoppedSource G₀.E G₀.N G₀.R
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) G₀.Q.C₁ (G₀.E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) G₀.Q.C₁ (G₀.E true).ρ)
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier G₀.E G₀.N G₀.R D G₀.Q.C₁ b χ i
    let J := d8ActualCompactInternalInterfaces G₀.E D G₀.Q.C₁ b χ ∪ d8ActualShortOriginalVerticals G₀.E
    let g := d8ActualStoppedLensMiddleAbscissa G₀.E G₀.Q ρ χ
    let y := fun k s => ((A k).point s).im
    lam=(p:ℝ)/(q:ℝ) → P₀ 6=ε → ρ=1/(Real.log (q:ℝ))^2 →
    Kmax=Xr+endpointRMax (9/4-2*Real.log 2) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam G₀.E G₀.Q false) (d8ActualStoppedLensSeam G₀.E G₀.Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (G₀.Q.c₁/G₀.Q.m) 1)*ρ) →
    (∀ (t : ℝ) k, ((A k).support ∩ y k ⁻¹' ({t}:Set ℝ)).Finite) →
    PhaseData a b u h R lam ε →
    ∀ (W : ∀ (c : Fin p→ℂ), c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      Σ β : ℝ, D10NativeBoundaryData G₀.E G₀.N G₀.R (q:ℝ) ρ β G₀.Sasm (H c)),
    (∀ (c : Fin p→ℂ), c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d))) →
    (∀ (c : Fin p→ℂ), c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∀ (j : Fin 2) z, z∉Bad → z.im≠0 → AnalyticAt ℂ (fun v => (H c v).ofLp j) z) →
    (∀ (c : Fin p→ℂ), c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧ ∀ w : ℂ, RF≤‖w‖ →
        w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) →
    (∀ l∈closedBall (0:ℂ) G₀.Q.S ∩ slitPlane,
      phaseWithRoot a u h R lam ε ((D true).Z l)
        (curvedRoot a b χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (let G₇ := physicalSzegoValueCap δ Kmax
     let K₇ := 2*Real.exp (szegoInfinityExponentCap G₇ L)*
       Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax C₀))
     let κ := exteriorRayDecayCoeff (endpointUMin C₀) (2*endpointRMax C₀)
       (endpointBMin C₀ E₀) (endpointRMax C₀)/(G₀.Q.U*G₀.Q.V)^(3/2:ℝ)
     D7CircleBudget (q:ℝ) ρ κ ε G₀.Q.V⁻¹ K₇ (Real.exp (G₇/2)) (Real.exp G₇)) →
    (∀ c : Fin p→ℂ, c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∀ k : Fin 2, ∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
        ContinuousAt (fun z => (H c z).ofLp k) (cartPoint (-T) t) ∧
        ContinuousAt (fun z => (H c z).ofLp k) (cartPoint T t)) →
    (∀ c : Fin p→ℂ, c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∀ (k : Fin 2) (l r y s : ℝ), y≠0 → 0<s →
        ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
          s≤‖cartPoint x y-(G₀.E false).chart.tip‖ →
          s≤‖cartPoint x y-(G₀.E true).chart.tip‖ →
          ∀ t : ℝ, |t-y| < e → cartPoint x t∉range (physicalMomentPoint a b χ) →
          ‖(H c (cartPoint x t)).ofLp k‖≤D₀) →
    (∀ c : Fin p→ℂ, c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∀ (k : Fin 2) (tip : Bool), ∃ r>0, ∃ K≥0, ∀ w∈ball (G₀.E tip).chart.tip r,
        w∉range (physicalMomentPoint a b χ) →
        ‖(H c w).ofLp k‖≤K*‖w-(G₀.E tip).chart.tip‖^(-(1/2):ℝ)) →
    (∀ j k : D8AugmentedHeightParent G₀.E G₀.N G₀.R, j≠k →
      ∀ z∈(d8AugmentedHeightParentCarrier G₀.E G₀.N G₀.R D G₀.Q.C₁ b χ) j∩(d8AugmentedHeightParentCarrier G₀.E G₀.N G₀.R D G₀.Q.C₁ b χ) k, z.im∈marks) →
    (∀ (k : D8StoppedArcIndex G₀.E G₀.N G₀.R) (j : Bool×Option Bool) z,
      z∈(A k).closedSource → (z∈curvedCut b χ ∨ z∈d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) G₀.Q.C₁ (G₀.E j.1).ρ) → z.im∈marks) →
    (∀ (j : Bool×Option Bool) z, z∈curvedCut b χ → z∈d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) G₀.Q.C₁ (G₀.E j.1).ρ → z.im∈marks) →
    (∀ (j : Bool×Option Bool) tip z, z∈d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) G₀.Q.C₁ (G₀.E j.1).ρ →
      z∈actualOriginalVerticalDiskPiece G₀.E tip → z.im∈marks) →
    (∀ j, y j 0∈marks ∧ y j (d8StoppedNativeHeightEndpoint G₀.E G₀.N G₀.R j)∈marks) →
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → y j s∈marks) →
    (∀ tip bank,
      let ev := actualInternalAiryDirection (actualAuxAiryDirection bank)
      let P := fun t : ℝ => (D tip).Z (ev*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip bank
      e∈Ioo 0 (G₀.Q.C₁*(G₀.E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) ev G₀.Q.C₁ (G₀.E tip).ρ = P '' Icc 0 e ∧
      g 0∈marks ∧ g e∈marks ∧ (∀ t∈Icc 0 e, deriv g t = 0 → g t∈marks)) →
    wronskian (psi (2*q)) p τ ≠ 0 := by
  obtain ⟨rCircle,hrCircle,hPoint⟩ :=
    wronskian_ne_zero_of_same_W_physical_square_bands_of_local_continuity C₀ E₀ hE₀
  refine ⟨rCircle,hrCircle,?_⟩
  intro G₀ hCircle F₁ F₂ Lchart q p hq τ hX
    a b u h R lam ρ Xr δ Kmax M L χ χ₂
    hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft hχ₁ hχ₁C hχ₂
    hTip hρE dlo dhi D C hZ hRadius hCut hSeed hSmall hAxis
    hF hFrames hdhi hC₁ hLipCut hLipRad hEvenClosed Xgeom hCenter hRail hLipC
    P₀ hAnchor hP₀ haP hbP huP hhP hRP hlamP hχ hρmax hρR hρS hM hPad hWidth hOrder
    hEven hδ hL hp marks hZero
    stop hStop hCollar gL graphC gU lL rL u₀ u₁ N G hχCont hEnds hRight htModel htMiddle
    hTipsSep hTiny hTurn hWidthR hρRstrict hWidthStrict hLower hUpper hUC hCutρ
    hMiddleGraph hMiddleEnds hCBox hq₁ hU₇ hR₂ hS₂ hρ₁ hCutQ hKSmall hReflect
    μ dloU dhiU dloL dhiL Lu Ll DU DL CU CL hInv hSameU hSameL hFU hdhiU hμ hOutAxis hOutSmall
    hKSingle hMiddle exit hTipsY hTipY hEndpointY hCircleY hRayY hSeamY
    ε d ell H A Bad carrier J g y
    hlam hε hρNorm hKNorm HT HS hClear hCal hMid hFib DP W hInt hLoc hFar
    hUpperPhase B hWall hReg hTips hContact hCross hKCross hVCross hEndsY hStat hAxisEvent
  refine hPoint G₀ hCircle F₁ F₂ Lchart (q:=q) (p:=p) hq τ hX hu hh hb hρ ha hb₂ hDegree
    hDepth hρb hLeft hχ₁ hχ₁C hχ₂ hTip hρE D C hZ hRadius hCut hSeed hSmall hAxis
    hF hFrames hdhi hC₁ hLipCut hLipRad hEvenClosed Xgeom hCenter hRail hLipC
    hAnchor hP₀ haP hbP huP hhP hRP hlamP hχ hρmax hρR hρS hM hPad hWidth hOrder
    hEven hδ hL hp marks hZero hlam hε hρNorm hKNorm HT HS hClear hCal hMid hFib DP
    W hInt hLoc hFar ?_
  intro coef hc hMom k pole hzC hzY
  let V := (W coef hc hMom).2
  have hFit : Bad ⊆ carrier :=
    d8ActualStoppedH_analyticBad_subset_augmentedHeightCarrier G₀.E G₀.N G₀.R G₀.Lip D
      G₀.hLip hTip G₀.hOut hEnds hZ (fun tip => (hCut tip).le) hAxis
  have hPar : (⋃ i, (A i).closedSource) =
      ⋃ j, (d8StoppedContourSource G₀.E G₀.N j).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier
      (d8StoppedArcParents G₀.E G₀.N G₀.R)
  have hSasm : G₀.Sasm = ⋃ i, (A i).closedSource :=
    G₀.hSasm.trans ((d8StoppedContour_closedSources_eq
      G₀.E G₀.N G₀.Lip G₀.hLip).symm.trans hPar.symm)
  have hzS : pole ∉ G₀.Sasm := by
    intro hz
    have hNative : pole ∈ ⋃ i, (A i).closedSource := hSasm ▸ hz
    exact hzC (hFit (Or.inl (Or.inl hNative)))
  have hG := fun i => V.literalWeighted_integrableOn hSasm hzS i k
  have hStrict : 128<d*a := by
    have hd : 0<d := by
      have hqR : 0<(q:ℝ) := by exact_mod_cast hq
      exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
    nlinarith only [HT.guarded_disk_margin, mul_nonneg hd.le hρ.le]
  have hMOne : 1<M := (le_max_left 1 _).trans_lt hM
  have hTipSigned (tip : Bool) : (G₀.E tip).chart.tip=cartPoint a (sideSign tip*b) := by
    rw [hTip]
    cases tip <;> simp [sideSign]
  have hKmax : Kmax=Xr+endpointRMax C₀ := by simpa only [hCBox] using hKNorm
  exact actual_stopped_H_growing_square_band_receipts_of_same_physical_W_of_local_continuity
    G₀.E G₀.Q G₀.F G₀.N G₀.R G₀.Lip G₀.hLip F₁ F₂ D C hF
    (fun tip => (hZ tip).symm) hρmax hSmall (fun _ => hdhi) hAxis
    stop hStop hCollar hρE gL graphC gU lL rL u₀ u₁ N G hq coef τ hX
    hu hh hb ha hb₂ hDegree hχCont hEnds hRight HT HS htModel htMiddle
    hTipSigned G₀.hOut hEven hχ₁ (fun _ => hC₁) hTipsSep hDepth hρb hTiny hTurn hOrder
    hPad hWidthR hρRstrict hWidthStrict hLower hUpper hUC hCutρ
    rfl rfl rfl rfl rfl rfl hMiddleGraph hMiddleEnds
    hE₀ hAnchor P₀ hP₀ hCBox ⟨haP,hbP,huP,hhP,hRP,hlamP⟩ hχ
    hq₁ hρNorm hKmax hU₇ hMOne hL hR₂ hS₂ hρ₁ hCutQ hKSmall hReflect
    hEvenClosed hLipC DU DL CU CL hInv hSameU hSameL hFU hdhiU hμ hOutAxis hOutSmall
    hχ₁C hχ₂ hLeft hKSingle hRadius hCut hSeed hMiddle
    marks exit hZero hTipsY hTipY hEndpointY hCircleY hRayY hSeamY pole hzY k
    V rfl hStrict hCal hε (hInt coef hc hMom) DP hUpperPhase B
    hG hzC hFit (hLoc coef hc hMom k) (hWall coef hc hMom k)
    (hReg coef hc hMom k) (hTips coef hc hMom k)
    hContact hCross hKCross hVCross hEndsY hFib hStat hAxisEvent

end
end Nuttall.DeficitI.D10ActualStoppedContour

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.wronskian_ne_zero_of_same_W_actual_growing_bands
