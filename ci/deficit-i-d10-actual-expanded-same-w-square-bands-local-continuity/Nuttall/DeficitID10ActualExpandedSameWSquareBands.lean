import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases
import Nuttall.DeficitID10ActualAnalyticBadSubsetAugmentedCarrier
import Nuttall.DeficitID10ActualExpandedSameWPhysicalPeriods

/-! Derive the native period from the actual growing physical squares
for exactly the dependent W used in D10. Neither the full period nor
a Cauchy formula on the removed internal set is an input. -/
namespace Nuttall.DeficitI.D10ActualStoppedContour

open Complex Set Filter Metric MeasureTheory TruncatedDeformation
open CurvedRoot LensCommonCollar LensHorizontalOverlap HomogeneousRow LowerEndpointGraph
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance OuterLog SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7500000 in
theorem expandedFixedBad_coefficients_of_same_W_square_bands_of_local_continuity
    (G₀ : D10ActualStoppedContour)
    (F₁ F₂ Lchart : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ Xr δ Kmax M L C₀ E₀ : ℝ}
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
    (hLipC : ∀ bank, IsCompact (G₀.Lip bank))
    {P₀ : PhaseParameterVector} (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP₀ : P₀∈saddleParamDomain C₀ E₀) (haP : a=P₀ 0) (hbP : b=P₀ 1)
    (hχ : χ=closedZeroCoordinate (P₀ 0) (P₀ 1) (P₀ 2) (P₀ 3) (P₀ 4) (P₀ 5) (P₀ 6) Xr)
    (hρmax : ρ∈Ioc 0 G₀.Q.ρmax) (hρR : ρ≤G₀.Q.R) (hρS : G₀.Q.U*ρ≤G₀.Q.S)
    (hM : max 1 (max (G₀.Q.V*(2*G₀.Q.C₁)) (G₀.Q.c₁/G₀.Q.m))<M)
    (hPad : G₀.Q.V*(G₀.Q.c₁*ρ)≤d8AxisFixedWidth G₀.Q) (hWidth : G₀.Q.c₁*ρ≤(G₀.Q.t₁-G₀.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam G₀.E G₀.Q false≤d8ActualStoppedLensSeam G₀.E G₀.Q true)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y) (hδ : 0<δ) (hL : 0≤L)
    (hp : 0<p)
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks) :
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
    (∀ (c : Fin p→ℂ) (hc : c≠0) (hMom : D10LiteralMomentZero q p a b d ε χ c),
      let V := (W c hc hMom).2
      ∀ (j : Fin 2) z, z∉carrier → z.im∉marks →
      ∀ᶠ T : ℝ in atTop, ∀ Y : Fin (marks.card+2)→ℝ,
        Y 0 = -T → Y (Fin.last (marks.card+1)) = T → StrictMono Y →
        Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ) →
        (∀ w∈carrier, -T<w.re ∧ w.re<T) →
        ∃ P : D8StoppedSquareBandCoordinates G₀.E G₀.N G₀.R (n:=marks.card) Y T carrier,
          D8StoppedSquareBandReceipts (n:=marks.card) P (fun v => (H c v).ofLp j)
            V.circle V.kind V.Hminus V.Δ z j) →
    ∀ (c : Fin p→ℂ), c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∃ β : ℝ, ∃ V : D10NativeBoundaryData G₀.E G₀.N G₀.R (q:ℝ) ρ β G₀.Sasm (H c),
        Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) ∧
        ∀ (j : Fin 2) z, z∉G₀.Sasm → z∉J → z.im∉marks →
          (H c z).ofLp j=(V.literalIntegral z).ofLp j := by
  intro ε d ell H A Bad carrier J g y HT HS hClear hCal hMid hFib hPhase W hInt hLoc hFar hPacket
  have hFit : Bad ⊆ carrier :=
    d8ActualStoppedH_analyticBad_subset_augmentedHeightCarrier G₀.E G₀.N G₀.R G₀.Lip D
      G₀.hLip hTip G₀.hOut ⟨HS.graph.left_end,HS.graph.right_end⟩
      hZ (fun tip => (hCut tip).le) hAxis
  refine G₀.expandedFixedBad_coefficients_of_same_W_augmented_periods marks D q p τ
    a b u h R lam d ε ρ χ ell W hInt ?_
  intro c hc hMom V j z hzC hzMark Fweight hWeight
  exact actual_stopped_H_hRep_of_growing_physical_height_atlases_of_local_continuity
    G₀.E G₀.Q G₀.F F₁ F₂ Lchart G₀.N G₀.R (p:=p) hq τ hX c
    hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft  hχ₁ hχ₁C hχ₂ G₀.hOut hTip hρE
    (dlo:=fun _ => dlo) (dhi:=fun _ => dhi) D C hZ hRadius hCut hSeed hSmall hAxis
    G₀.Lip G₀.hLip hLipC hE₀ hAnchor hP₀ haP hbP hχ hρmax hρR hρS hM hPad hWidth hOrder
    hEven hδ hL hp V.circle V.kind V.Hminus V.Δ marks hZero z hzMark j
    HT HS hClear hCal (hInt c hc hMom) hMid hFib (hLoc c hc hMom j) hFit hzC hPhase
    (hFar c hc hMom) hWeight (hPacket c hc hMom j z hzC hzMark)

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem expandedFixedBad_coefficients_of_same_W_square_bands
    (G₀ : D10ActualStoppedContour)
    (F₁ F₂ Lchart : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    {a b u h R lam ρ Xr δ Kmax M L C₀ E₀ : ℝ}
    {χ χ₂ : ℝ→ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : G₀.Q.V*G₀.Q.S≤b) (hρb : ρ<b) (hLeft : a<χ 0-ρ)
    (hχm : Measurable χ)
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
    (hLipC : ∀ bank, IsCompact (G₀.Lip bank))
    {P₀ : PhaseParameterVector} (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP₀ : P₀∈saddleParamDomain C₀ E₀) (haP : a=P₀ 0) (hbP : b=P₀ 1)
    (hχ : χ=closedZeroCoordinate (P₀ 0) (P₀ 1) (P₀ 2) (P₀ 3) (P₀ 4) (P₀ 5) (P₀ 6) Xr)
    (hρmax : ρ∈Ioc 0 G₀.Q.ρmax) (hρR : ρ≤G₀.Q.R) (hρS : G₀.Q.U*ρ≤G₀.Q.S)
    (hM : max 1 (max (G₀.Q.V*(2*G₀.Q.C₁)) (G₀.Q.c₁/G₀.Q.m))<M)
    (hPad : G₀.Q.V*(G₀.Q.c₁*ρ)≤d8AxisFixedWidth G₀.Q) (hWidth : G₀.Q.c₁*ρ≤(G₀.Q.t₁-G₀.Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam G₀.E G₀.Q false≤d8ActualStoppedLensSeam G₀.E G₀.Q true)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y) (hδ : 0<δ) (hL : 0≤L)
    (hp : 0<p)
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks) :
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
    (∀ (c : Fin p→ℂ) (hc : c≠0) (hMom : D10LiteralMomentZero q p a b d ε χ c),
      let V := (W c hc hMom).2
      ∀ (j : Fin 2) z, z∉carrier → z.im∉marks →
      ∀ᶠ T : ℝ in atTop, ∀ Y : Fin (marks.card+2)→ℝ,
        Y 0 = -T → Y (Fin.last (marks.card+1)) = T → StrictMono Y →
        Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ) →
        (∀ w∈carrier, -T<w.re ∧ w.re<T) →
        ∃ P : D8StoppedSquareBandCoordinates G₀.E G₀.N G₀.R (n:=marks.card) Y T carrier,
          D8StoppedSquareBandReceipts (n:=marks.card) P (fun v => (H c v).ofLp j)
            V.circle V.kind V.Hminus V.Δ z j) →
    ∀ (c : Fin p→ℂ), c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      ∃ β : ℝ, ∃ V : D10NativeBoundaryData G₀.E G₀.N G₀.R (q:ℝ) ρ β G₀.Sasm (H c),
        Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) ∧
        ∀ (j : Fin 2) z, z∉G₀.Sasm → z∉J → z.im∉marks →
          (H c z).ofLp j=(V.literalIntegral z).ofLp j := by
  exact @expandedFixedBad_coefficients_of_same_W_square_bands_of_local_continuity
    G₀ F₁ F₂ Lchart q p hq τ hX a b u
    h R lam ρ Xr δ Kmax M L C₀ E₀ χ
    χ₂ hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft hχ₁
    hχ₁C hχ₂ hTip hρE dlo dhi D C hZ hRadius hCut hSeed
    hSmall hAxis hLipC P₀ hE₀ hAnchor hP₀ haP hbP hχ hρmax hρR
    hρS hM hPad hWidth hOrder hEven hδ hL hp marks hZero

end
end Nuttall.DeficitI.D10ActualStoppedContour

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.expandedFixedBad_coefficients_of_same_W_square_bands

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.expandedFixedBad_coefficients_of_same_W_square_bands_of_local_continuity
