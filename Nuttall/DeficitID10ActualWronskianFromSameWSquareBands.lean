import Nuttall.DeficitID10ActualExpandedSameWSquareBands
import Nuttall.DeficitID10ActualExpandedFixedBadBoundaryReceipts

namespace Nuttall.DeficitI.D10ActualStoppedContour

open Complex Set Filter Metric MeasureTheory TruncatedDeformation
open CurvedRoot LensCommonCollar LensHorizontalOverlap HomogeneousRow LowerEndpointGraph
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance OuterLog SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
/-- Pointwise nonvanishing from one actual physical preparation and the
same coefficient-indexed W in each exact growing-square packet. The small
circle radius is chosen first. No uniform rank-window preparation is claimed. -/
theorem wronskian_ne_zero_of_same_W_physical_square_bands_of_local_continuity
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
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks),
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
    wronskian (psi (2*q)) p τ ≠ 0 := by
  obtain ⟨rCircle,hrCircle,hAway⟩ :=
    exists_actualD10_literalBoundaryReceiptsAway_with_oldVerticals C₀ E₀ hE₀
  refine ⟨rCircle,hrCircle,?_⟩
  intro G₀ hCircle F₁ F₂ Lchart q p hq τ hX
    a b u h R lam ρ Xr δ Kmax M L χ χ₂
    hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft hχ₁ hχ₁C hχ₂
    hTip hρE dlo dhi D C hZ hRadius hCut hSeed hSmall hAxis
    hF hFrames hdhi hC₁ hLipCut hLipRad hEvenClosed Xgeom hCenter hRail hLipC
    P₀ hAnchor hP₀ haP hbP huP hhP hRP hlamP hχ hρmax hρR hρS hM hPad hWidth hOrder
    hEven hδ hL hp marks hZero ε d ell H A Bad carrier J g y
    hlam hε hρNorm hKNorm HT HS hClear hCal hMid hFib hPhase W hInt hLoc hFar hPacket
  have hReady := G₀.expandedFixedBad_coefficients_of_same_W_square_bands_of_local_continuity F₁ F₂ Lchart
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (Xr:=Xr) (M:=M)
    hq τ hX hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft hχ₁ hχ₁C hχ₂
    hTip hρE D C hZ hRadius hCut hSeed hSmall hAxis hLipC hE₀ hAnchor hP₀ haP hbP hχ
    hρmax hρR hρS hM hPad hWidth hOrder hEven hδ hL hp marks hZero
    HT HS hClear hCal hMid hFib hPhase W hInt hLoc hFar hPacket
  have hd : 0<d := by
    have hqR : 0<(q:ℝ) := by exact_mod_cast hq
    exact mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hCircleTip (tip : Bool) : (G₀.E tip).chart.tip=d8CircleCenter (P₀ 0) (P₀ 1) tip := by
    rw [hTip,←haP,←hbP]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter, cauchyD8CircleCenter, cartPoint, Complex.mul_re, Complex.mul_im]
  have hChiNorm : χ = closedZeroCoordinate a b u h R lam ε Xr := by
    rw [hχ, ←haP, ←hbP, ←huP, ←hhP, ←hRP, ←hlamP, hε]
  obtain ⟨Xcut,_,hTail,hReceipts⟩ :=
    hAway P₀ Xr hP₀ hAnchor G₀ hCircleTip hCircle q p τ hq hX ρ Lchart dlo dhi D hF
    marks Xgeom δ Kmax M L (δ/2) (physicalSzegoDerivativeCap δ) (physicalSzegoValueCap δ Kmax)
    (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a)
    (hlamP ▸ hlam) hε
    (huP ▸ hu) (hhP ▸ hh) (hbP ▸ huP ▸ hhP ▸ hb₂) hρ.le hd (haP ▸ hClear)
    (by simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using hEvenClosed)
    hCenter
    (by simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using hRail)
    (by simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using HT)
    (by simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using HS)
    hFrames hdhi hC₁ (fun tip => (hCut tip).le)
    (by simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using hLipCut) hLipRad
    (by
      erw [←haP, ←hbP, ←huP, ←hhP, ←hRP, ←hlamP, hε, ←hChiNorm]
      exact hReady)
  have hRec : G₀.LiteralBoundaryReceiptsAway
      ((d8ActualCompactInternalInterfaces G₀.E D G₀.Q.C₁ b χ ∪ d8ActualShortOriginalVerticals G₀.E) ∪
        cauchyHorizontalEventExceptions marks Xcut) q p a b u h R lam d ε ρ χ ell := by
    simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using hReceipts
  have hTail' : ∀ᶠ x : ℝ in atTop, (x:ℂ)∉
      ((d8ActualCompactInternalInterfaces G₀.E D G₀.Q.C₁ b χ ∪ d8ActualShortOriginalVerticals G₀.E) ∪
        cauchyHorizontalEventExceptions marks Xcut) := by
    simpa only [←haP,←hbP,←huP,←hhP,←hRP,←hlamP,hε,←hChiNorm,←hχ] using hTail
  exact G₀.wronskian_ne_zero_of_literalBoundaryReceiptsAway _ hTail'
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq p τ hX
    (by simpa only [hKNorm,hρNorm,hlam,hChiNorm,d,ε] using HT)
    (by simpa only [hKNorm,hρNorm,hlam,hChiNorm,d,ε] using HS)
    (by simpa only [hρNorm,hlam,hChiNorm,d,ε,ell] using hRec)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9500000 in
/-- Compatibility theorem. Global measurability is no longer needed. -/
theorem wronskian_ne_zero_of_same_W_physical_square_bands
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
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks),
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
    wronskian (psi (2*q)) p τ ≠ 0 := by
  obtain ⟨rCircle,hrCircle,hReady⟩ :=
    wronskian_ne_zero_of_same_W_physical_square_bands_of_local_continuity C₀ E₀ hE₀
  refine ⟨rCircle,hrCircle,?_⟩
  intro G₀ hCircle F₁ F₂ Lchart q p hq τ hX
    a b u h R lam ρ Xr δ Kmax M L χ χ₂
    hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft _hχm hχ₁ hχ₁C hχ₂
  exact hReady G₀ hCircle F₁ F₂ Lchart
    (q:=q) (p:=p) hq τ hX
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (ρ:=ρ)
    (Xr:=Xr) (δ:=δ) (Kmax:=Kmax) (M:=M) (L:=L) (χ:=χ) (χ₂:=χ₂)
    hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft hχ₁ hχ₁C hχ₂

end
end Nuttall.DeficitI.D10ActualStoppedContour

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.wronskian_ne_zero_of_same_W_physical_square_bands

#print axioms Nuttall.DeficitI.D10ActualStoppedContour.wronskian_ne_zero_of_same_W_physical_square_bands_of_local_continuity
