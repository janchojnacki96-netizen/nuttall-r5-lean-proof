import Nuttall.DeficitIActualStoppedHGrowingSquareBandReceiptsOfSamePhysicalW
import Nuttall.DeficitIActualStoppedSquareCircleD7FieldsOfRadius

/-! Radius-parametric actual native bank and same-W packet.
The finite calendar, crops, evaluation, and contours are unchanged. -/

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube EndpointPositivity SzegoInfinity
open RightStripBoundary RightStripGlobalGraphEnds OuterPhysicalPrefactor
open Airy Airy.Saddle
open scoped Topology Matrix Interval ComplexConjugate
noncomputable section


set_option maxHeartbeats 14000000 in
set_option maxRecDepth 8192 in
theorem actual_stopped_square_native_ordinary_banks_of_same_physical_calendar_of_radius
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ρ b : ℝ} {χ : ℝ → ℝ}
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {L : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ} (F₁ F₂ : Bool → ℂ → ℂ)
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ tip z, F tip z = L tip (z-(E tip).chart.tip))
    (hZ : ∀ t, (D t).Z = (E t).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : ∀ tip, 0 < dhi tip)
    (hAxis : ∀ tip, ∀ t ∈ Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ tip right, let s := stop tip right
      2*(Q.C₁*ρ) ≤ s ∧ s ≤ Q.S ∧
      ((D tip).Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam E Q tip)
    (hCollar : ∀ t right, ((E t).collar (endpointLensUpper t right)).stop = Q.C₁*ρ)
    (hρE : ∀ t, (E t).ρ=ρ)
    (gL c gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (G : ∀ right, D8LipMiddleData (gL right) (c right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    {q p : ℕ} (hq : 0 < q) (coef : Fin p→ℂ) (τ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*τ))
    {a u h R₀ lam dTube δ Kmax MTube Xr Ls η Bcap Gcap : ℝ}
    (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ MTube 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η Bcap Gcap χ (deriv χ) (weightLog dTube) U V W)
    (htModel : ∀ t j, ∀ z∈modelSupport ρ Q.c₁ Q.C₁
      ((E t).collar (endpointLensUpper t j)).start (stop t j) (endpointLensUpper t j),
      (E t).chart.Z z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (htMiddle : ∀ j, ∀ z∈graphPoint (d8LipMiddleAbscissa (rL j) (u₀ j) (gL j) (c j) (gU j)) '' Icc (lL j) (u₁ j),
      z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hDeriv : ∀ t∈Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hDhi : ∀ tip, 2*dhi tip≤Q.C₁)
    (hTips : ∀ tip, 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀) (hTurn : 2*(Q.C₁*ρ)≤Q.S)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidthR : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hρR : ρ<Q.R) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hUC : Q.U<Q.C₁) (hCutρ : Q.C₁*ρ≤Q.S)
    (hEta : η=δ/2) (hBcap : Bcap=physicalSzegoDerivativeCap δ)
    (hGcap : Gcap=physicalSzegoValueCap δ Kmax)
    (hU : U=physicalCutTube (curvedCut b χ) (MTube*ρ))
    (hV : V=physicalWeightLogDomain dTube) (hW : W=physicalSzegoGuard a)
    (hMiddleGraph : ∀ right, d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (c right) (gU right)=
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ right)
    (hMiddleEnds : ∀ right, lL right=d8ActualStoppedLensSeam E Q false ∧
      u₁ right=d8ActualStoppedLensSeam E Q true)
    {n : ℕ} (Y : Fin (n+2)→ℝ) (frame : ℝ)
    (P : D8StoppedSquareBandCoordinates E M R Y frame
      (⋃ j, d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (band : Fin (n+1)≃bands)
    (hBand : ∀ i, (band i).1=(Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ a : D8AugmentedHeightParent E M R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ a) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i)≃Sigma (fun a : D8AugmentedHeightParent E M R =>
      Fin (rows (band i) a).count))
    (hLabel : ∀ i e, P.label i e=(ord i e).1)
    (hRow : ∀ i e t, P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t)
    (hGap : ∀ i : Fin (n+1), Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y))
    (hEndpointMarks : actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ Set.range Y)
    (hCircleMarks : ∀ tip, (E tip).chart.tip.im-ρ∈Set.range Y ∧
      (E tip).chart.tip.im+ρ∈Set.range Y)
    (hRayMarks : ∀ tip, ((E tip).outRay 0).im∈Set.range Y)
    (hSeamMarks : ∀ tip, d8ActualStoppedLensSeam E Q tip∈Set.range Y)
    (hContact : ∀ j k : D8AugmentedHeightParent E M R, j≠k →
      ∀ v∈d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ j ∩
        d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ k, v.im∈Set.range Y)
    (hMiddleRegular : ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      y∉Set.range Y →
      let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
        g false y<χ y ∧ χ y<g true y)
    {CBox EBox : ℝ} (hEBox : 0≤EBox)
    (hXR : Nuttall.DeficitI.RightStripGlobalGraph.RightAnchor CBox EBox Xr)
    (p₇ : PhaseParameterVector) (hp₇ : p₇∈saddleParamDomain CBox EBox)
    (hCBox : CBox=9/4-2*Real.log 2)
    (hParam : a=p₇ 0 ∧ b=p₇ 1 ∧ u=p₇ 2 ∧ h=p₇ 3 ∧ R₀=p₇ 4 ∧ lam=p₇ 5)
    (hχ₇ : χ=closedZeroCoordinate (p₇ 0) (p₇ 1) (p₇ 2) (p₇ 3) (p₇ 4) (p₇ 5) (p₇ 6) Xr)
    (hq₁ : 1<q) (hKmax : Kmax=Xr+endpointRMax CBox)
    (hU₇ : ∀ tip, Q.U=(10/9:ℝ)*dhi tip)
    (hMTube : 1<MTube) (hLs : 0≤Ls)
    (hR₂ : 2*ρ≤Q.R) (hS₂ : Q.U*(2*ρ)≤Q.S) (hρ₁ : 2*ρ≤1)
    (hCutQ : Q.C₁*ρ<Q.S) (hKSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hReflect : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l))
    (hEvenClosed : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hCross : ∀ j z, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)) j).closedSource →
      (z∈curvedCut b χ ∨ (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ)) → z.im∈Set.range Y) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let G₇ := physicalSzegoValueCap δ Kmax
    let K₇ := 2*Real.exp (szegoInfinityExponentCap G₇ Ls)*
      Real.exp (physicalSzegoExponentCap δ Kmax Ls)*Real.sqrt (Real.sqrt (3*endpointRMax CBox))
    let κ := exteriorRayDecayCoeff (endpointUMin CBox) (2*endpointRMax CBox)
      (endpointBMin CBox EBox) (endpointRMax CBox)/(Q.U*Q.V)^(3/2:ℝ)
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    ell=upperVerticalGConstant a u h R₀ lam ε → p₇ 6=ε → dTube=d →
    128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    PhaseData a b u h R₀ lam ε →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
      phaseWithRoot a u h R₀ lam ε ((D true).Z l)
        (curvedRoot a b χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    D7CircleBudget (q:ℝ) ρ κ ε Q.V⁻¹ K₇ (Real.exp (G₇/2)) (Real.exp G₇) →
    ∀ i e j, P.label i e=Sum.inl j → ∀ y∈Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ vW vE : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 vW) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 vE) := by
  intro ε d G₇ K₇ κ H hEll hε hd hClear hDensity DP hPhase B
  have HTO : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ) := hd ▸ HT
  have HSO : SzegoLocalTubeData a b Xr Ls (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
    rw [←hEta,←hBcap,←hGcap,←hd,←hU,←hV,←hW]
    exact HS
  have hD₇ :
      ∀ tip (v : ℂ), ‖v-(E tip).chart.tip‖=ρ →
      v.im∉Set.range Y → v∉range (physicalMomentPoint a b χ) →
      let w := if tip then v else conj v
      let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true)
        (fun z => phaseWithRoot a u h R₀ lam ε z (curvedRoot a b χ z))
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
        q p a b u h R₀ lam d ε χ coef ell z
      ∃ T : D7CircleTrace (q:ℝ) ρ κ ε Q.V⁻¹ K₇ (Real.exp (G₇/2)) (Real.exp G₇),
        d7CircleUpper T=PU w ∧ T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) ∧
        ContinuousAt PU w ∧ ContinuousAt S v := by
    rcases hParam with ⟨ha₇,hb₇,hu₇,hh₇,hR₇,hlam₇⟩
    have haDiff : p₇ 2 - p₇ 3 = p₇ 0 := by
      rw [← hu₇, ← hh₇, ← ha₇]
      exact ha.symm
    subst a; subst b; subst u; subst h; subst R₀; subst lam
    subst ell
    subst Kmax
    have hTip₇ (t : Bool) : (E t).chart.tip=cartPoint (p₇ 0) ((if t then 1 else -1)*(p₇ 1)) := by
      cases t with
      | false => simpa [haDiff, sideSign] using hTip false
      | true => simpa [haDiff, sideSign] using hTip true
    have hEnds₇ : χ (-p₇ 1)=p₇ 0 ∧ χ (p₇ 1)=p₇ 0 := by
      simpa only [haDiff] using hEnds
    have DP₇ : PhaseData (p₇ 0) (p₇ 1) (p₇ 2) (p₇ 3) (p₇ 4) (p₇ 5) ε := by
      simpa only [haDiff] using DP
    simp only [haDiff]
    exact actual_stopped_square_circle_D7_fields_of_same_physical_calendar_of_radius (ρ:=ρ)
      hEBox hXR p₇ hp₇ hq hq₁ τ hX coef hCBox hε hχ₇ E Q F F₁ F₂ L D C hF hZ hTip₇ hOut
      hU₇ hdhi hDhi (fun t s hs => by rw [hZ]; exact hAxis t s hs) hReflect hMTube hLs
      hEvenClosed hEnds₇ M R (Set.range Y) hRayMarks hCross DP₇ (by simpa only [haDiff] using hClear.le)
      (by simpa only [haDiff] using HTO) (by simpa only [haDiff] using HSO)
      hρb hR₂ hS₂ hCutQ hρ₁
      hKSmall hρE
      (fun t j => by
        have he : endpointLensUpper t (endpointLensUpper t j)=j := by cases t <;> cases j <;> rfl
        simpa only [he] using hCollar t (endpointLensUpper t j))
      (by simpa only [haDiff] using hPhase)
  have hTip' (t : Bool) : (E t).chart.tip=cartPoint a (if t then b else -b) := by
    rw [hTip t]
    cases t <;> simp [sideSign]
  have hOrig (i : Fin (n+1)) (e : Fin (P.m i)) (j : D8StoppedArcIndex E M R)
      (hj : P.label i e=Sum.inl j) (hn : ∀ t : Bool, j.1≠Sum.inl (t,Sum.inr none))
      (y : ℝ) (hy : y∈Ioo (Y i.castSucc) (Y i.succ)) :
      cartPoint (P.X i e.castSucc.succ y) y∉range (physicalMomentPoint a b χ) := by
    have ho := actual_stopped_square_label_point_on_own_carrier E M R D Q.C₁ b χ Y frame P
      bands band hBand rows ord hLabel hRow i e y hy
    rw [hj] at ho
    exact actual_regular_augmented_edge_off_original_source E M R D Q.C₁ a b χ (Set.range Y)
      hEnds hTip' hOut (Sum.inl j) (by simp) (by intro t; simp)
      (by
        intro k t hk he
        have he' : j=k := Sum.inl.inj he
        exact hn t ((congrArg Sigma.fst he').trans hk))
      (by rw [cartPoint_im]; exact Set.disjoint_left.mp (hGap i) hy) hContact ho
  exact actual_stopped_square_native_ordinary_banks_of_physical_families E Q F M R Lip hLip
    F₁ F₂ D C hF hZ hρ hSmall hdhi hAxis stop hStop hCollar hρE gL c gU lL rL u₀ u₁ N G
    hq coef τ hX ell hu hh hb ha hb₂ hDegree hχ hEnds hRight HT HS htModel htMiddle hTip hOut hEven
    hDeriv hDhi hTips hDepth hρb hTiny hTurn hSeam hPad hWidthR hρR hWidth hLower hUpper hUC
    hCutρ hEta hBcap hGcap hU hV hW hMiddleGraph hMiddleEnds Y frame P bands band hBand rows ord
    hLabel hRow hGap hEndpointMarks hCircleMarks hRayMarks hSeamMarks hOrig
    (fun y hy hCal => by
      obtain ⟨hL,hR,hχ,hLeft,hRight⟩ := hMiddleRegular y hy hCal
      refine ⟨hL,hR,hχ,hLeft,hRight,fun right tip => ?_⟩
      exact actual_closed_middle_height_strict_disk_clearance E Q hρE hWidth hLower hUpper
        (by simpa only [cartPoint_im] using Ioo_subset_Icc_self hy) tip)
    hd hClear hDensity B hD₇

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
theorem actual_stopped_H_growing_square_band_receipts_of_same_physical_W_of_local_continuity_of_radius
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {ρ b : ℝ} {χ : ℝ → ℝ}
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {L : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ} (F₁ F₂ : Bool → ℂ → ℂ)
    (D : ∀ t, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ tip z, F tip z = L tip (z-(E tip).chart.tip))
    (hZ : ∀ t, (D t).Z = (E t).chart.Z) (hρ : ρ ∈ Ioc 0 Q.ρmax)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdhi : ∀ tip, 0 < dhi tip)
    (hAxis : ∀ tip, ∀ t ∈ Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ tip right, let s := stop tip right
      2*(Q.C₁*ρ) ≤ s ∧ s ≤ Q.S ∧
      ((D tip).Z (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam E Q tip)
    (hCollar : ∀ t right, ((E t).collar (endpointLensUpper t right)).stop = Q.C₁*ρ)
    (hρE : ∀ t, (E t).ρ=ρ)
    (gL c gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (M right) (E false).chart.Z (E true).chart.Z
      ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (c right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (G : ∀ right, D8LipMiddleData (gL right) (c right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    {q p : ℕ} (hq : 0 < q) (coef : Fin p→ℂ) (τ : ℝ)
    (hXτ : 0 < Real.pi*Real.exp (4*τ))
    {a u h R₀ lam dTube δ Kmax MTube Xr Ls η Bcap Gcap : ℝ}
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ MTube 128 (curvedCut b χ))
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr Ls η Bcap Gcap χ (deriv χ) (weightLog dTube) U V W)
    (htModel : ∀ t j, ∀ z∈modelSupport ρ Q.c₁ Q.C₁
      ((E t).collar (endpointLensUpper t j)).start (stop t j) (endpointLensUpper t j),
      (E t).chart.Z z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (htMiddle : ∀ j, ∀ z∈graphPoint (d8LipMiddleAbscissa (rL j) (u₀ j) (gL j) (c j) (gU j)) '' Icc (lL j) (u₁ j),
      z ∈ physicalCutTube (curvedCut b χ) (MTube*ρ))
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hDeriv : ∀ t∈Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hDhi : ∀ tip, 2*dhi tip≤Q.C₁)
    (hTipsSep : ∀ tip, 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hTiny : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀) (hTurn : 2*(Q.C₁*ρ)≤Q.S)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidthR : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hρR : ρ<Q.R) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hUC : Q.U<Q.C₁) (hCutρ : Q.C₁*ρ≤Q.S)
    (hEta : η=δ/2) (hBcap : Bcap=physicalSzegoDerivativeCap δ)
    (hGcap : Gcap=physicalSzegoValueCap δ Kmax)
    (hU : U=physicalCutTube (curvedCut b χ) (MTube*ρ))
    (hV : V=physicalWeightLogDomain dTube) (hW : W=physicalSzegoGuard a)
    (hMiddleGraph : ∀ right, d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (c right) (gU right)=
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ right)
    (hMiddleEnds : ∀ right, lL right=d8ActualStoppedLensSeam E Q false ∧
      u₁ right=d8ActualStoppedLensSeam E Q true)
    {CBox EBox : ℝ} (hEBox : 0≤EBox)
    (hXR : Nuttall.DeficitI.RightStripGlobalGraph.RightAnchor CBox EBox Xr)
    (p₇ : PhaseParameterVector) (hp₇ : p₇∈saddleParamDomain CBox EBox)
    (hCBox : CBox=9/4-2*Real.log 2)
    (hParam : a=p₇ 0 ∧ b=p₇ 1 ∧ u=p₇ 2 ∧ h=p₇ 3 ∧ R₀=p₇ 4 ∧ lam=p₇ 5)
    (hχ₇ : χ=closedZeroCoordinate (p₇ 0) (p₇ 1) (p₇ 2) (p₇ 3) (p₇ 4) (p₇ 5) (p₇ 6) Xr)
    (hq₁ : 1<q) (hKmax : Kmax=Xr+endpointRMax CBox)
    (hU₇ : ∀ tip, Q.U=(10/9:ℝ)*dhi tip)
    (hMTube : 1<MTube) (hLs : 0≤Ls)
    (hR₂ : 2*ρ≤Q.R) (hS₂ : Q.U*(2*ρ)≤Q.S) (hρ₁ : 2*ρ≤1)
    (hCutQ : Q.C₁*ρ<Q.S) (hKSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hReflect : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l))
    (hEvenClosed : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hLipC : ∀ bank, IsCompact (Lip bank))
    {μ dloU dhiU dloL dhiL : ℝ} {Lu Ll : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) Lu Q.R Q.S dloU dhiU Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Ll Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, DL.Z (conj z)=conj (DU.Z z))
    (hSameU : (D true).Z=DU.Z) (hSameL : (D false).Z=DL.Z)
    (hFU : F true=fun z => Lu (z-cartPoint a b))
    (hdhiU : 0<dhiU) (hμ : 0<μ) (hOutAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re)
    (hOutSmall : Q.K*(2*ρ)<μ/Q.V)
    {χ₂ : ℝ→ℝ}
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (hLeft : a<χ 0-ρ)
    (hKSingle : ∀ t : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if t then b else -b)‖=ρ}={v})
    (hRadius : ∀ t, (E t).chart.R=Q.S)
    (hCut : ∀ t, Q.C₁*(E t).ρ<Q.S)
    (hSeed : ∀ t k : Bool, ∃ s : ℝ, s∈Ioo (-(E t).chart.R) (E t).chart.R ∧
      ((E t).chart.velocity k s).im≠0)
    (hMiddle : ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
        g false y<χ y ∧ χ y<g true y)
    (marks₀ : Finset ℝ) (exit : Bool→Option Bool→ℝ)
    (hZero : (0:ℝ)∈marks₀) (hTipsY : -b∈marks₀ ∧ b∈marks₀)
    (hTipY : ∀ t, (E t).chart.tip.im∈marks₀)
    (hEndpointY : actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ (marks₀:Set ℝ))
    (hCircleY : ∀ t, (E t).chart.tip.im-ρ∈marks₀ ∧ (E t).chart.tip.im+ρ∈marks₀)
    (hRayY : ∀ t, ((E t).outRay 0).im∈marks₀)
    (hSeamY : ∀ t, d8ActualStoppedLensSeam E Q t∈marks₀)
    {Sasm : Set ℂ} {βquant : ℝ} (pole : ℂ) (hPoleMark : pole.im∉marks₀) (k : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hXτ)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R₀ lam ε
    let G₇ := physicalSzegoValueCap δ Kmax
    let K₇ := 2*Real.exp (szegoInfinityExponentCap G₇ Ls)*
      Real.exp (physicalSzegoExponentCap δ Kmax Ls)*Real.sqrt (Real.sqrt (3*endpointRMax CBox))
    let κ := exteriorRayDecayCoeff (endpointUMin CBox) (2*endpointRMax CBox)
      (endpointBMin CBox EBox) (endpointRMax CBox)/(Q.U*Q.V)^(3/2:ℝ)
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Cbad := d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ
    let Bad := ((⋃ k, (A k).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)
    let carrier := ⋃ i, Cbad i
    let y := fun k s => ((A k).point s).im
    ∀ Wdata : D10NativeBoundaryData E M R (q:ℝ) ρ βquant Sasm H,
    let GG := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation Wdata.circle Wdata.kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Wdata.Hminus j s) (Wdata.Δ j s)).ofLp k
    dTube=d → 128<d*a → 2/R₀=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) → p₇ 6=ε →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    PhaseData a b u h R₀ lam ε →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
      phaseWithRoot a u h R₀ lam ε ((D true).Z l)
        (curvedRoot a b χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    D7CircleBudget (q:ℝ) ρ κ ε Q.V⁻¹ K₇ (Real.exp (G₇/2)) (Real.exp G₇) →
    (∀ j, IntegrableOn (GG j) (A j).support volume) →
    pole∉carrier → Bad⊆carrier →
    (∀ z∉Bad, z.im≠0 → AnalyticAt ℂ (fun v => (H v).ofLp k) z) →
    (∀ᶠ T : ℝ in atTop, ∀ t : ℝ,
      ContinuousAt (fun z => (H z).ofLp k) (cartPoint (-T) t) ∧
      ContinuousAt (fun z => (H z).ofLp k) (cartPoint T t)) →
    (∀ l r y s : ℝ, y≠0 → 0<s → ∃ D₀>0, ∃ e>0, ∀ x∈Icc l r,
      s≤‖cartPoint x y-(E false).chart.tip‖ →
      s≤‖cartPoint x y-(E true).chart.tip‖ →
      ∀ t : ℝ, |t-y| < e → cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp k‖≤D₀) →
    (∀ tip : Bool, ∃ u₀>0, ∃ C₀≥0, ∀ w∈ball (E tip).chart.tip u₀,
      w∉range (physicalMomentPoint a b χ) →
      ‖(H w).ofLp k‖≤C₀*‖w-(E tip).chart.tip‖^(-(1/2):ℝ)) →
    (∀ j k : D8AugmentedHeightParent E M R, j≠k →
      ∀ z∈Cbad j∩Cbad k, z.im∈marks₀) →
    (∀ (k : D8StoppedArcIndex E M R) (j : Bool×Option Bool) z,
      z∈(A k).closedSource → (z∈curvedCut b χ ∨ z∈d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) Q.C₁ (E j.1).ρ) → z.im∈marks₀) →
    (∀ (j : Bool×Option Bool) z, z∈curvedCut b χ → z∈d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) Q.C₁ (E j.1).ρ → z.im∈marks₀) →
    (∀ (j : Bool×Option Bool) tip z, z∈d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) Q.C₁ (E j.1).ρ →
      z∈actualOriginalVerticalDiskPiece E tip → z.im∈marks₀) →
    (∀ j, y j 0∈marks₀ ∧ y j (d8StoppedNativeHeightEndpoint E M R j)∈marks₀) →
    (∀ (v : ℝ) j, ((A j).support ∩ y j ⁻¹' ({v} : Set ℝ)).Finite) →
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → y j s∈marks₀) →
    (∀ tip bank,
      let ev := actualInternalAiryDirection (actualAuxAiryDirection bank)
      let P := fun t : ℝ => (D tip).Z (ev*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip bank
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) ev Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈marks₀ ∧ g e∈marks₀ ∧ (∀ t∈Icc 0 e, deriv g t = 0 → g t∈marks₀)) →
    ∀ᶠ T : ℝ in atTop, ∀ Y : Fin (marks₀.card+2)→ℝ,
      Y 0 = -T → Y (Fin.last (marks₀.card+1)) = T → StrictMono Y →
      Set.range Y = ({-T,T}:Set ℝ) ∪ (marks₀ : Set ℝ) →
      (∀ z∈carrier, -T<z.re ∧ z.re<T) →
      ∃ P : D8StoppedSquareBandCoordinates E M R (n:=marks₀.card) Y T carrier,
        D8StoppedSquareBandReceipts P (fun v => (H v).ofLp k)
          Wdata.circle Wdata.kind Wdata.Hminus Wdata.Δ pole k := by
  intro ε d ell G₇ K₇ κ H A Cbad Bad carrier y Wdata GG
    hd hClear hCal hε hDensity DP hPhase B hG hPoleC hFit hLoc hWall hReg hTips
    hContact hCross hKCross hVCross hEndsY hFib hStat hAxisEvent
  classical
  have hTip' (tip : Bool) : (E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip]
    cases tip <;> simp [sideSign]
  have hTipRe (tip : Bool) : (E tip).chart.tip.re=a := by rw [hTip',cartPoint_re]
  have HTO : PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ) := hd ▸ HT
  have HSO : SzegoLocalTubeData a b Xr Ls (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (MTube*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) := by
    rw [←hEta,←hBcap,←hGcap,←hd,←hU,←hV,←hW]
    exact HS
  have hRay : ∀ tip, ((E tip).outRay 0).im∈(marks₀:Set ℝ) := hRayY
  have hExt : ∀ tip, (E tip).chart.tip.im-(E tip).ρ∈(marks₀:Set ℝ) ∧
      (E tip).chart.tip.im+(E tip).ρ∈(marks₀:Set ℝ) := by
    intro tip
    simpa only [hρE, Finset.mem_coe] using hCircleY tip
  have hShort : ∀ tip, let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈(marks₀:Set ℝ) ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈(marks₀:Set ℝ) := by
    intro tip
    cases tip
    · exact ⟨(hExt false).1,hTipY false⟩
    · exact ⟨hTipY true,(hExt true).2⟩
  have hChoice := actual_stopped_growing_square_coordinates_from_fixed_events
    E Q M R D C hb χ (deriv χ) χ₂ (fun t ht => ⟨hDeriv t ht,hχ₂ t ht⟩)
    marks₀ exit hOut (fun t => (hZ t).symm) hRadius hCut hSeed (a:=a) Lip hLip hLipC hχ hTipRe
    hContact hTipsY hRay hExt hShort hEndsY hFib hStat hAxisEvent
  filter_upwards [hChoice,hWall,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (|pole.im|),eventually_gt_atTop (|χ 0|+ρ)] with T hCT hWallT hT hPT hRailT
  intro Y hBot hTop hSort hRange _
  obtain ⟨band,hBand,rows,l,r,inv,hFrag₀,P,ord,hLabel,hX,hEnds₀,hCover⟩ :=
    hCT Y hBot hTop hSort hRange
  let bands := (d8ActualTrimmedSquareHeightGaps (insert (-T) (insert T marks₀)) (-T) T : Set (ℝ×ℝ))
  have hIn {t : ℝ} (ht : t∈marks₀) : t∈Set.range Y := by
    rw [hRange]
    exact Or.inr ht
  have hGap (i : Fin (marks₀.card+1)) : Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hlo : i.castSucc < j := hSort.lt_iff_lt.mp ht.1
    have hhi : j < i.succ := hSort.lt_iff_lt.mp ht.2
    change i.val < j.val at hlo
    change j.val < i.val+1 at hhi
    omega
  have hPoleY (e : Fin (marks₀.card+2)) : Y e≠pole.im := by
    intro he
    have hY : pole.im∈Set.range Y := ⟨e,he⟩
    rw [hRange] at hY
    rcases hY with hh|hh
    · rcases Set.mem_insert_iff.mp hh with h|h
      · linarith only [h,hPT,neg_le_abs pole.im]
      · have h' := Set.mem_singleton_iff.mp h
        linarith only [h',hPT,le_abs_self pole.im]
    · exact hPoleMark hh
  have hOwn (i : Fin (marks₀.card+1)) (e : Fin (P.m i)) (t : ℝ)
      (ht : t∈Ioo (Y i.castSucc) (Y i.succ)) :
      cartPoint (P.X i e.castSucc.succ t) t∈Cbad (P.label i e) :=
    actual_stopped_square_label_point_on_own_carrier E M R D Q.C₁ b χ Y T P bands
      band hBand rows ord hLabel (fun i e t => (hX i e t).1) i e t ht
  have hCont (i : Fin (marks₀.card+1)) (e : Fin (P.m i+2)) (t : ℝ)
      (ht : t∈Ioo (Y i.castSucc) (Y i.succ)) :
      ContinuousWithinAt (P.X i e) (Ioo (Y i.castSucc) (Y i.succ)) t :=
    (P.jets i e t ht).1.continuousAt.continuousWithinAt
  have hNat := actual_stopped_square_native_ordinary_banks_of_same_physical_calendar_of_radius
    E Q F M R Lip hLip F₁ F₂ D C hF hZ hρ hSmall hdhi hAxis stop hStop hCollar hρE
    gL c gU lL rL u₀ u₁ N G hq coef τ hXτ ell hu hh hb ha hb₂ hDegree hχ hEnds hRight HT HS
    htModel htMiddle hTip hOut hEven hDeriv hDhi hTipsSep hDepth hρb hTiny hTurn hSeam hPad hWidthR
    hρR hWidth hLower hUpper hUC hCutρ hEta hBcap hGcap hU hV hW hMiddleGraph hMiddleEnds
    Y T P bands band hBand rows ord hLabel (fun i e t => (hX i e t).1) hGap
    (fun _ hy => hIn (hEndpointY hy))
    (fun tip => ⟨hIn (hCircleY tip).1,hIn (hCircleY tip).2⟩)
    (fun tip => hIn (hRayY tip)) (fun tip => hIn (hSeamY tip))
    (fun i j h z hz => hIn (hContact i j h z hz))
    (fun t ht _ => hMiddle t ht)
    hEBox hXR p₇ hp₇ hCBox hParam hχ₇ hq₁ hKmax hU₇ hMTube hLs hR₂ hS₂ hρ₁
    hCutQ hKSmall hReflect hEvenClosed
    (fun j z hz h => by
      apply hIn
      rcases h with hk|⟨e,hm⟩
      · exact hCross j (false,none) z hz (Or.inl hk)
      · exact hCross j e z hz (Or.inr hm))
    rfl hε hd hClear hDensity DP hPhase B
  obtain ⟨lb,ub,ii,hTrimEnds,hFrag⟩ := actual_stopped_square_native_fragments_on_same_P E M R D Q.C₁ b χ
    Y T P bands band hBand rows ord hLabel (fun i e t => ⟨(hX i e t).1,(hX i e t).2.1⟩)
    l r inv (by
      intro ζ i e
      have hh := hEnds₀ ζ i e
      cases he : ord i e with
      | mk parent edge =>
        cases parent <;> simpa only [he] using hh) hFrag₀
  have hAllAux (i : Fin (marks₀.card+1)) (e : Fin (P.m i)) tag
      (ht : P.label i e=Sum.inr tag) (y : ℝ) (hy : y∈Ioo (Y i.castSucc) (Y i.succ)) :
      ∃ v : ℂ,
        Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
          (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) ∧
        Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
          (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) := by
    exact actual_stopped_square_auxiliary_ordinary_banks_of_physical_families_of_local_continuity
      E Q F F₁ F₂ L hq τ hXτ coef DU DL CU CL hInv D C hSameU hSameL hF
      hTip hρE (fun t => (by linarith only [hρb,hTipsSep t])) hOut hb hu hρ.1 hρb hMTube.le
      hR₂ hS₂ hKSmall hdhiU hμ hOutAxis hOutSmall hdhi hDhi hCutρ hχ hEnds hDeriv
      hEvenClosed hRight hDegree M R hFU (fun t => (hZ t).symm) hχ₁C hχ₂
      (fun t s hs => by rw [hZ]; exact hAxis t s hs) hKSingle hSmall hSeam
      (fun t ht => by
        obtain ⟨hL,hR,_,hl,hr⟩ := hMiddle t ht
        exact ⟨hL,hR,hl,hr⟩)
      (P.X i) (P.label i) hy.1 hy.2 (Set.range Y) (hGap i)
      (fun t => hIn (hTipY t)) (fun t => hIn (hRayY t)) (fun t => hIn (hSeamY t))
      (fun e t ht => hCont i e t ht) (P.strict i) (hOwn i) (P.fibres i)
      (fun j z hz ht => by
        apply hIn
        rcases ht with hK | ⟨e, hA⟩
        · exact hCross j (false,none) z hz (Or.inl hK)
        · exact hCross j e z hz (Or.inr hA))
      (fun z hz ⟨e,hA⟩ => hIn (hKCross e z hz hA))
      (fun j tip z hz hv => hIn (hVCross j tip z hz hv))
      k HTO HSO hClear hh ha hb₂ hCal hDensity (by simpa only [hSameU] using hPhase) e tag ht y ⟨le_rfl,le_rfl⟩
  have hLocT (i : Fin (marks₀.card+1)) (z : ℂ)
      (hz : z.im∈Ioo (Y i.castSucc) (Y i.succ)) (ho : z∉carrier) :
      AnalyticAt ℂ (fun v => (H v).ofLp k) z :=
    hLoc z (fun hf => ho (hFit hf)) (fun he => (Set.disjoint_left.mp (hGap i)) hz (he.symm ▸ hIn hZero))
  have hSmallTrim : ∀ᶠ ζ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (marks₀.card+1),
      Y i.castSucc<Y i.castSucc+ζ ∧ Y i.castSucc+ζ<Y i.succ-ζ ∧ Y i.succ-ζ<Y i.succ := by
    apply Filter.eventually_all.2
    intro i
    have hIdx : i.castSucc < i.succ := by
      change i.val < i.val + 1
      omega
    have hp : Y i.castSucc < Y i.succ := hSort hIdx
    have hg : 0 < (Y i.succ-Y i.castSucc)/2 := by linarith
    have hUp₀ : ∀ᶠ z : ℝ in 𝓝 (0:ℝ), z < (Y i.succ-Y i.castSucc)/2 := Iio_mem_nhds hg
    have hUp : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z < (Y i.succ-Y i.castSucc)/2 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds hUp₀
    filter_upwards [hUp,
      (self_mem_nhdsWithin : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), z∈Ioi 0)] with z h₁ h₂
    have h₁' : z<(Y i.succ-Y i.castSucc)/2 := h₁
    have h₂' : 0<z := h₂
    exact ⟨by linarith only [h₂'],by linarith only [h₁'],by linarith only [h₂']⟩
  have hCap := actual_stopped_H_fixed_square_physical_caps_eventually_intervalIntegrable_of_local_continuity E Q F F₁ F₂ L
    M R hq τ hXτ coef hu hh hb hρ.1 hT ha hb₂ hDegree hDepth hρb hLeft
    (by linarith only [hRailT,neg_le_abs (χ 0)]) (by linarith only [hRailT,le_abs_self (χ 0)])
    hDeriv hχ₁C hχ₂ hOut hTip' hρE D C (fun t => (hZ t).symm) hRadius hCut hSeed
    Y pole hPoleY k HTO HSO hClear.le hCal hDensity hFib hLoc
    (fun i hi s hs => hReg (-T) T (Y i) s hi hs) hTips
  refine ⟨P,actual_stopped_H_square_band_receipts_of_W E Q F q p a b u h R₀ lam d ε ρ χ coef ell
    M R D Wdata Y T pole k P lb ub ii hPoleC hWallT hLocT hNat hAllAux hFrag ?_
    (hCover Wdata.circle Wdata.kind Wdata.Hminus Wdata.Δ pole k hG)⟩
  filter_upwards [hSmallTrim,hCap] with ζ hζ hc
  intro i
  exact ⟨(hζ i).1,(hζ i).2.1,(hζ i).2.2,hTrimEnds ζ i,hc i⟩

/- Compatibility for callers carrying the former global measurability hypothesis. -/

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_native_ordinary_banks_of_same_physical_calendar_of_radius
#print axioms Nuttall.DeficitI.actual_stopped_H_growing_square_band_receipts_of_same_physical_W_of_local_continuity_of_radius
