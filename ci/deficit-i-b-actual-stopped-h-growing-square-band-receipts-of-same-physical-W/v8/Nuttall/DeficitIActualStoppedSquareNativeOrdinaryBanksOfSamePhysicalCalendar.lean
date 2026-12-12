import Nuttall.DeficitIActualStoppedSquareNativeOrdinaryBanksOfPhysicalFamilies
import Nuttall.DeficitIActualStoppedSquareCircleD7FieldsOfPhysicalCalendar
import Nuttall.DeficitIActualRegularAugmentedEdgeOriginalSourceClear

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar LensEndpointAngles LensPhysicalOrientation
  LensHorizontalOverlap LensActualEndpointSupport TruncatedDeformation HomogeneousRow
  CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter PhysicalCutClearance
  SzegoLocalTubeBound SzegoPhysicalTube EndpointPositivity SzegoInfinity
open RightStripBoundary RightStripGlobalGraphEnds OuterPhysicalPrefactor
open Airy Airy.Saddle
open scoped Topology Matrix ComplexConjugate
noncomputable section

/-- The actual two middle seams are shifted by the same fixed
positive height width, inward from each endpoint axis. Consequently
every point at any closed middle height is strictly outside both
endpoint disks when the common physical radius is smaller than
that width. No source membership or extra calendar margin is needed. -/
theorem actual_closed_middle_height_strict_disk_clearance
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) {ρ : ℝ}
    (hρE : ∀ tip, (E tip).ρ=ρ) (hWidth : ρ<d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    {z : ℂ} (hz : z.im∈Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true))
    (tip : Bool) : (E tip).ρ<‖z-(E tip).chart.tip‖ := by
  rw [hρE]
  have hI := Complex.abs_im_le_norm (z-(E tip).chart.tip)
  rw [Complex.sub_im] at hI
  have hC : conj (-(Q.t₀:ℂ))= -(Q.t₀:ℂ) := by
    apply Complex.ext <;> simp [Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]
  cases tip
  · have h := hz.1
    simp only [d8ActualStoppedLensSeam,Bool.false_eq_true,if_false] at h
    linarith only [hWidth,hLower,h,le_abs_self (z.im-(E false).chart.tip.im),hI]
  · have h := hz.2
    simp only [d8ActualStoppedLensSeam,if_true,d8ConjugateChartFn,hC,Complex.conj_im,neg_neg] at h
    linarith only [hWidth,hUpper,h,neg_le_abs (z.im-(E true).chart.tip.im),hI]


set_option maxHeartbeats 9500000 in
set_option maxRecDepth 8192 in
/-- Native ordinary bank dispatcher on the same P. The paired D7
fields are derived from the original C/D geometric frame and same
finite heights; the sole radius hierarchy is the actual log scale,
and the preselected D7 bound is independent of the tube width. -/
theorem actual_stopped_square_native_ordinary_banks_of_same_physical_calendar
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
    (hq₁ : 1<q) (hρq : ρ=1/(Real.log (q:ℝ))^2) (hKmax : Kmax=Xr+endpointRMax CBox)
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
    subst ρ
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
    exact actual_stopped_square_circle_D7_fields_of_same_physical_calendar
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

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_closed_middle_height_strict_disk_clearance
#print axioms Nuttall.DeficitI.actual_stopped_square_native_ordinary_banks_of_same_physical_calendar
