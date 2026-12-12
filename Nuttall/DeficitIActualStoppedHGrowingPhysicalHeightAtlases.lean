import Nuttall.DeficitIActualStoppedHFixedSquareFrameAndLimits
import Nuttall.DeficitIActualStoppedHCalendarBoundsFromClosedZero
import Nuttall.DeficitIActualStoppedHFixedSquareFromPhysicalHeightAtlas
import Nuttall.DeficitIActualStoppedHGrowingSquareFlux
import Nuttall.DeficitID10ActualFixedSquareHeightCalendar
import Mathlib.Data.Set.Finite.Lattice

namespace Nuttall.DeficitI
open Complex Set Filter Metric Bornology MeasureTheory CurvedRoot TruncatedDeformation
open LensCommonCollar LensHorizontalOverlap HomogeneousRow LowerEndpointGraph
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalCutClearance OuterLog SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- Only the finite geometry and exact coordinate choices of one actual
sorted square. Native indices and auxiliary labels stay disjoint. -/
structure D8StoppedSquareBandCoordinates
    (E : Bool→CauchyLensEndpointAssemblyData) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {n : ℕ} (Y : Fin (n+2)→ℝ)
    (T : ℝ) (carrier : Set ℂ) where
  m : Fin (n+1)→ℕ
  X : ∀ i : Fin (n+1), Fin (m i+2)→ℝ→ℝ
  X₁ : ∀ i : Fin (n+1), Fin (m i+2)→ℝ→ℝ
  X₂ : ∀ i : Fin (n+1), Fin (m i+2)→ℝ→ℝ
  label : ∀ i : Fin (n+1), Fin (m i)→D8AugmentedHeightParent E MM RR
  start : ℝ → (i : Fin (n+1)) → Fin (m i) → ℝ
  stop : ℝ → (i : Fin (n+1)) → Fin (m i) → ℝ
  first : ∀ i t, t∈Ioo (Y i.castSucc) (Y i.succ) → X i 0 t = -T
  last : ∀ i t, t∈Ioo (Y i.castSucc) (Y i.succ) → X i (Fin.last (m i+1)) t = T
  strict : ∀ i t, t∈Ioo (Y i.castSucc) (Y i.succ) → StrictMono (fun e => X i e t)
  jets : ∀ i e t, t∈Ioo (Y i.castSucc) (Y i.succ) →
    HasDerivAt (X i e) (X₁ i e t) t ∧ HasDerivAt (X₁ i e) (X₂ i e t) t
  edgeSet : ∀ i e t, t∈Ioo (Y i.castSucc) (Y i.succ) → e≠0 → e≠Fin.last (m i+1) →
    cartPoint (X i e t) t∈carrier
  fibres : ∀ i w, w∈carrier → w.im∈Ioo (Y i.castSucc) (Y i.succ) →
    ∃ e, w.re=X i e w.im

/-- The two finite per-square inputs that must yet come from the
actual face assembly: native reindexing, and actual bank/edge data.
No equality for the Cauchy representation is a field. -/
def D8StoppedSquareBandReceipts
    {E : Bool→CauchyLensEndpointAssemblyData} {M : Bool→D8StoppedLipParent→CauchyAnalyticSource}
    {R : D8StoppedArcRefinement M} {n : ℕ} {Y : Fin (n+2)→ℝ} {T : ℝ} {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates E M R Y T carrier)
    (H : ℂ→ℂ) (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R→ℝ→D8Row)
    (Δ : D8StoppedArcIndex E M R→ℝ→D8JumpMatrix) (z : ℂ) (k : Fin 2) : Prop :=
    let W := fun w => H w/(w-z)
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let trim := fun j δ => ((A j).support ∩ {s : ℝ | ∀ v∈Set.range Y, δ≤|y j s-v|}) ∩ {s : ℝ | |y j s|≤T}
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i + δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i - δ
    let comp := fun (δ : ℝ) (i : Fin (n+1)) (f : Fin (P.m i+1)) => extendFrom (physicalHorizontalStripFace (P.X i) (α δ i) (β δ i) f) H
    let localNative := fun (δ : ℝ) (i : Fin (n+1)) (j : Fin (P.m i)) =>
      match P.label i j with
      | Sum.inl l => ∫ s in P.start δ i j..P.stop δ i j, G l s
      | Sum.inr _ => 0
    let Native := fun (δ : ℝ) (i : Fin (n+1)) => ∑ j : Fin (P.m i), localNative δ i j
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∑ i, Native δ i = ∑ j, ∫ s in trim j δ, G j s) ∧
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      (∀ (f : Fin (P.m i+1)) t, t∈Icc (α δ i) (β δ i) → ∃ v : ℂ,
        Tendsto H (𝓝[{w : ℂ | P.X i f.castSucc w.im < w.re}] (cartPoint (P.X i f.castSucc t) t)) (𝓝 v)) ∧
      (∀ (f : Fin (P.m i+1)) t, t∈Icc (α δ i) (β δ i) → ∃ v : ℂ,
        Tendsto H (𝓝[{w : ℂ | w.re < P.X i f.succ w.im}] (cartPoint (P.X i f.succ t) t)) (𝓝 v)) ∧
      (∀ t∈({α δ i, β δ i} : Set ℝ), IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume
        (P.X i 0 t) (P.X i (Fin.last (P.m i+1)) t)) ∧
      (∀ e : Fin (P.m i),
        cauchyArcCauchyScale 1 *
          (graphUpward (fun w => comp δ i e.castSucc w/(w-z)) (α δ i) (β δ i) (P.X i e.castSucc.succ) (P.X₁ i e.castSucc.succ) -
           graphUpward (fun w => comp δ i e.succ w/(w-z)) (α δ i) (β δ i) (P.X i e.succ.castSucc) (P.X₁ i e.succ.castSucc)) =
          localNative δ i e))

set_option maxHeartbeats 6700000 in
set_option maxRecDepth 8192 in
/-- From the actual finite bands on the actual calendar of each large
square to the native full Cauchy formula. The cap and wall limits are
ordinary, the outer term vanishes by literal D7, and the jump density
keeps exactly the same coefficient, sources, orientation, and phases. -/
theorem actual_stopped_H_hRep_of_growing_physical_height_atlases_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M L C₀ E₀ : ℝ}
    {χ χ₂ : ℝ→ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b) (hLeft : a<χ 0-ρ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hρE : ∀ t, (E t).ρ=ρ)
    {dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip
      (Lchart t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (sideSign t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
      ((E t).chart.velocity k s).im≠0)
    (hSmall : 2*Q.c₁≤Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (MM bank i).closedSource))
    (hLipC : ∀ bank, IsCompact (Lip bank))
    {P₀ : PhaseParameterVector} (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP₀ : P₀∈saddleParamDomain C₀ E₀) (haP : a=P₀ 0) (hbP : b=P₀ 1)
    (hχ : χ=closedZeroCoordinate (P₀ 0) (P₀ 1) (P₀ 2) (P₀ 3) (P₀ 4) (P₀ 5) (P₀ 6) Xr)
    (hρmax : ρ∈Ioc 0 Q.ρmax) (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))<M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y) (hδ : 0<δ) (hL : 0≤L)
    (hp : 0<p)
    (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E MM RR→ℝ→D8Row)
    (Δ : D8StoppedArcIndex E MM RR→ℝ→D8JumpMatrix)
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks) (pole : ℂ) (hzMark : pole.im∉marks) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E MM RR D Q.C₁ b χ i
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let y := fun k s => ((A k).point s).im
    let G := fun k s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind k.1:ℂ) *
        ((A k).tangent s/((A k).point s-pole))) * (d8RowMul (Hminus k s) (Δ k s)).ofLp j
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ (t : ℝ) k, ((A k).support ∩ y k ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    Bad ⊆ carrier → pole∉carrier →
    PhaseData a b u h R lam ε →
    (∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧ ∀ w : ℂ, RF≤‖w‖ →
      w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) →
    (∀ k, IntegrableOn (G k) (A k).support volume) →
    (∀ᶠ T : ℝ in atTop, ∀ Y : Fin (marks.card+2)→ℝ,
      Y 0 = -T → Y (Fin.last (marks.card+1)) = T → StrictMono Y →
      Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ) →
      (∀ z∈carrier, -T<z.re ∧ z.re<T) →
      ∃ P : D8StoppedSquareBandCoordinates E MM RR (n:=marks.card) Y T carrier,
        D8StoppedSquareBandReceipts (n:=marks.card) P (fun v => (H v).ofLp j) circle kind Hminus Δ pole j) →
    (H pole).ofLp j = ∑ k, ∫ s in (A k).support, G k s := by
  intro ε d ell H A Bad carrier g y G HT HS hClear hCal hInt hMid hFib hLoc hFit hzC DP hFar hG hPacket
  classical
  have hC (t : Bool) : Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t)
      (E t).chart.Z (D t).Z₁ (sideSign t) := by
    rw [hZ t]
    exact C t
  have hBounds := actual_stopped_H_calendar_bounds_from_closedZero_of_local_continuity E Q F F₁ F₂ (fun t => (D t).Z₁)
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hE₀ hAnchor hP₀ haP hbP hχ hC
    hTip hρE hOut hρmax hρb hSmall hu hρR hρS hM hPad hWidth hOrder hAxis  hEven
    hχ₁ hχ₁C hχ₂ hδ hL ell HT HS hClear hInt hMid
  have hTips (tip : Bool) : ∃ r>0, ∃ K≥0, ∀ w∈ball (E tip).chart.tip r,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp j‖≤K*‖w-(E tip).chart.tip‖^(-(1/2):ℝ) := by
    obtain ⟨r,hr,K,hK,hB⟩ := hBounds.2 tip
    exact ⟨r,hr,K,hK,fun w hw hoff => hB w hw hoff j⟩
  have hFrames := actual_stopped_H_eventually_fixed_square_frame_and_limits_of_local_continuity
    E Q F F₁ F₂ Lchart MM RR hq τ hX c hu hh hb hρ ha hb₂ hDegree hDepth hρb hLeft
     hχ₁ hχ₁C hχ₂ hOut hTip hρE D C hZ hRadius hCut hSeed hSmall hAxis Lip hLip hLipC pole j
    HT HS hClear hCal hInt hMid hFib hLoc hTips
  have hCalendar := actual_growing_square_height_calendar_of_marks marks pole hzMark
  obtain ⟨K,hK,hDecay⟩ := actual_stopped_H_decay_cocompact_of_D7 E Q F F₁ F₂ (fun t => (D t).Z₁)
    hp c ell hC hρ hSmall hAxis HT DP hDegree HS hFar hMid
  have hOuter := actual_stopped_H_growing_square_outer_flux_tendsto_zero E Q F q p
    a b u h R lam d ε ρ δ Kmax M K χ c ell pole j hK
    ⟨HS.graph.left_end,HS.graph.right_end⟩ HT
    (hDecay.mono (fun _ h hOff => h hOff j))
  apply actual_stopped_H_hRep_of_fixed_square_formulas E Q F q p a b u h R lam d ε ρ χ c ell
    MM RR circle kind Hminus Δ pole j hG hOuter
  filter_upwards [hFrames,hCalendar,hPacket] with T hFrame hCalT hP
  obtain ⟨_,hZI,hZR,hWallSet,hAmbient,hBoundsT⟩ := hFrame
  obtain ⟨_,_,_,Y,hBot,hTop,hMono,hRange,hGap,hPole⟩ := hCalT
  obtain ⟨P,hRec⟩ := hP Y hBot hTop hMono hRange hWallSet
  have hHits (k : D8StoppedArcIndex E MM RR) :
      ((A k).support ∩ y k ⁻¹' Set.range Y).Finite := by
    apply (Set.finite_iUnion (fun i : Fin (marks.card+2) => hFib (Y i) k)).subset
    intro s hs
    obtain ⟨i,hi⟩ := hs.2
    have hOne : s∈((A k).support ∩ y k ⁻¹' ({Y i}:Set ℝ)) :=
      ⟨hs.1,Set.mem_singleton_iff.mpr hi.symm⟩
    exact mem_iUnion_of_mem i hOne
  have hLoc' (i : Fin (marks.card+1)) (w : ℂ)
      (hy : w.im∈Ioo (Y i.castSucc) (Y i.succ)) (hw : w∉carrier) :
      AnalyticAt ℂ (fun v => (H v).ofLp j) w := by
    apply hLoc w (fun h => hw (hFit h))
    intro hzero
    have h0 : (0:ℝ)∈Set.range Y := by rw [hRange]; exact Or.inr hZero
    exact (Set.disjoint_left.mp (hGap i).2) hy (by simpa only [hzero] using h0)
  obtain ⟨hLo,hHi,hWalls⟩ := hBoundsT Y hBot hTop hPole
    (fun i hi s hs => hBounds.1 j (-T) T (Y i) s hi hs)
  unfold D8StoppedSquareBandReceipts at hRec
  have hFixed := actual_stopped_H_fixed_square_of_physical_height_atlas E Q F q p a b u h R lam d ε ρ χ c ell
    MM RR D Q.C₁ circle kind Hminus Δ pole j T Y hBot hTop hMono
    P.m P.X P.X₁ P.X₂ P.label P.start P.stop hHits hG hRec.1 hLo hHi hWalls hZI hZR hPole hzC
    P.first P.last P.strict P.jets P.edgeSet P.fibres hLoc' (fun t _ => hAmbient t) hRec.2
  have hCart (x y : ℝ) : (x:ℂ)+(y:ℂ)*I = cartPoint x y := by
    unfold cartPoint
    rw [mul_comm (y:ℂ) I]
  simpa only [graphHorizontal,hCart] using hFixed

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_hRep_of_growing_physical_height_atlases
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lchart : Bool→ℂ→ℂ) (MM : Bool→D8StoppedLipParent→CauchyAnalyticSource)
    (RR : D8StoppedArcRefinement MM) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax M L C₀ E₀ : ℝ}
    {χ χ₂ : ℝ→ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hρ : 0<ρ)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b) (hLeft : a<χ 0-ρ)
    (hχm : Measurable χ)
    (hχ₁ : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hρE : ∀ t, (E t).ρ=ρ)
    {dlo dhi : Bool→ℝ}
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip
      (Lchart t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (sideSign t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
      ((E t).chart.velocity k s).im≠0)
    (hSmall : 2*Q.c₁≤Q.C₁)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (MM bank i).closedSource))
    (hLipC : ∀ bank, IsCompact (Lip bank))
    {P₀ : PhaseParameterVector} (hE₀ : 0≤E₀) (hAnchor : RightAnchor C₀ E₀ Xr)
    (hP₀ : P₀∈saddleParamDomain C₀ E₀) (haP : a=P₀ 0) (hbP : b=P₀ 1)
    (hχ : χ=closedZeroCoordinate (P₀ 0) (P₀ 1) (P₀ 2) (P₀ 3) (P₀ 4) (P₀ 5) (P₀ 6) Xr)
    (hρmax : ρ∈Ioc 0 Q.ρmax) (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))<M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y) (hδ : 0<δ) (hL : 0≤L)
    (hp : 0<p)
    (circle : Bool→ℝ) (kind : Bool→D8StoppedLipParent→D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E MM RR→ℝ→D8Row)
    (Δ : D8StoppedArcIndex E MM RR→ℝ→D8JumpMatrix)
    (marks : Finset ℝ) (hZero : (0:ℝ)∈marks) (pole : ℂ) (hzMark : pole.im∉marks) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let carrier := ⋃ i, d8AugmentedHeightParentCarrier E MM RR D Q.C₁ b χ i
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let y := fun k s => ((A k).point s).im
    let G := fun k s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind k.1:ℂ) *
        ((A k).tangent s/((A k).point s-pole))) * (d8RowMul (Hminus k s) (Δ k s)).ofLp j
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    (∀ y∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∈Icc (-b) b ∧ ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    (∀ (t : ℝ) k, ((A k).support ∩ y k ⁻¹' ({t}:Set ℝ)).Finite) →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp j) z) →
    Bad ⊆ carrier → pole∉carrier →
    PhaseData a b u h R lam ε →
    (∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧ ∀ w : ℂ, RF≤‖w‖ →
      w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) →
    (∀ k, IntegrableOn (G k) (A k).support volume) →
    (∀ᶠ T : ℝ in atTop, ∀ Y : Fin (marks.card+2)→ℝ,
      Y 0 = -T → Y (Fin.last (marks.card+1)) = T → StrictMono Y →
      Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ) →
      (∀ z∈carrier, -T<z.re ∧ z.re<T) →
      ∃ P : D8StoppedSquareBandCoordinates E MM RR (n:=marks.card) Y T carrier,
        D8StoppedSquareBandReceipts (n:=marks.card) P (fun v => (H v).ofLp j) circle kind Hminus Δ pole j) →
    (H pole).ofLp j = ∑ k, ∫ s in (A k).support, G k s := by
  exact @actual_stopped_H_hRep_of_growing_physical_height_atlases_of_local_continuity
    E Q F F₁ F₂ Lchart MM RR q p hq τ
    hX c a b u h R lam ρ Xr δ Kmax
    M L C₀ E₀ χ χ₂ hu hh hb hρ ha hb₂
    hDegree hDepth hρb hLeft hχ₁ hχ₁C hχ₂ hOut hTip hρE dlo dhi
    D C hZ hRadius hCut hSeed hSmall hAxis Lip hLip hLipC P₀
    hE₀ hAnchor hP₀ haP hbP hχ hρmax hρR hρS hM hPad hWidth
    hOrder hEven hδ hL hp circle kind Hminus Δ marks hZero pole
    hzMark j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.D8StoppedSquareBandCoordinates
#print axioms Nuttall.DeficitI.D8StoppedSquareBandReceipts
#print axioms Nuttall.DeficitI.actual_stopped_H_hRep_of_growing_physical_height_atlases

#print axioms Nuttall.DeficitI.actual_stopped_H_hRep_of_growing_physical_height_atlases_of_local_continuity
