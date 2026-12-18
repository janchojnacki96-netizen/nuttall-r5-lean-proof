import Nuttall.DeficitIActualStoppedHPairedCircleFieldsAtRegularPoint
import Nuttall.DeficitIActualRegularNativeCircleD7SectorAdmission
import Nuttall.DeficitIActualEndpointProfileNativeEntrance

namespace Nuttall.DeficitI
open Complex Set Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
  LensCommonCollar LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation LowerEndpointGraph
  HomogeneousRow PhysicalPhaseAdapter OuterLog EndpointPositivity SzegoInfinity
open RightStripBoundary RightStripGlobalGraphEnds OuterPhysicalPrefactor
open Airy Airy.Saddle
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Produce the actual native-circle hD7 field from the same literal
upper-level Mellin parameters, physical charts, native refinement
and calendar. A circle point can choose its native membership
witness, but cannot choose different curve, Mellin or norm data. -/
theorem actual_stopped_square_circle_D7_fields_of_same_physical_calendar
    {CBox EBox Xr δ Lcap MTube : ℝ} (hE : 0≤EBox)
    (hXR : Nuttall.DeficitI.RightStripGlobalGraph.RightAnchor CBox EBox Xr)
    (p₇ : PhaseParameterVector) (hp : p₇∈saddleParamDomain CBox EBox)
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    (hC : CBox=9/4-2*Real.log 2)
    (hε : p₇ 6=(mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹)
    {χ : ℝ→ℝ} (hχ : χ=closedZeroCoordinate (p₇ 0) (p₇ 1) (p₇ 2) (p₇ 3) (p₇ 4) (p₇ 5) (p₇ 6) Xr)
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ L : Bool→ℂ→ℂ) {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ tip z, F tip z=L tip (z-(E tip).chart.tip))
    (hZ : ∀ tip, (D tip).Z=(E tip).chart.Z)
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint (p₇ 0) ((if tip then 1 else -1)*(p₇ 1)))
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hU : ∀ tip, Q.U=(10/9:ℝ)*dhi tip) (hdhi : ∀ tip, 0<dhi tip)
    (hC₁ : ∀ tip, 2*dhi tip≤Q.C₁)
    (hAxis : ∀ tip r, r∈Icc 0 Q.S → (D tip).Z (-(r:ℂ))∈curvedCut (p₇ 1) χ)
    (hGerm : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l))
    (hM : 1<MTube) (hL : 0≤Lcap)
    (hEven : ∀ y∈Icc (-(p₇ 1)) (p₇ 1), χ (-y)=χ y)
    (hEnds : χ (-(p₇ 1))=(p₇ 0) ∧ χ (p₇ 1)=(p₇ 0))
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M)
    (Y : Set ℝ) (hRay : ∀ tip, ((E tip).outRay 0).im∈Y)
    (hCross : ∀ j z, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M RR)) j).closedSource →
      (z∈curvedCut (p₇ 1) χ ∨ (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ)) → z.im∈Y)
    :
    let a := p₇ 0
    let b := p₇ 1
    let u := p₇ 2
    let h := p₇ 3
    let R := p₇ 4
    let lam := p₇ 5
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax CBox
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G Lcap)*
      Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*Real.sqrt (Real.sqrt (3*endpointRMax CBox))
    let κ := exteriorRayDecayCoeff (endpointUMin CBox) (2*endpointRMax CBox)
      (endpointBMin CBox EBox) (endpointRMax CBox)/(Q.U*Q.V)^(3/2:ℝ)
    let rExit := fun (tip side : Bool) => ((E tip).collar side).start
    let PU := actualD7UpperCircleValue (q:ℝ) ρ a b d χ (deriv χ) (F true)
      (fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z))
    PhaseData a b u h R lam ε →
    128≤d*a →
    PhysicalCutTubeClearance a δ Kmax d ρ MTube 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      G χ (deriv χ) (weightLog d) (physicalCutTube (curvedCut b χ) (MTube*ρ))
      (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    ρ<b → 2*ρ≤Q.R → Q.U*(2*ρ)≤Q.S → Q.C₁*ρ<Q.S → 2*ρ≤1 →
    Q.K*(2*ρ)≤Q.V⁻¹/8 →
    (∀ tip, (E tip).ρ=ρ) →
    (∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      phaseWithRoot a u h R lam ε ((D true).Z l) (curvedRoot a b χ ((D true).Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ∀ tip (v : ℂ), ‖v-(E tip).chart.tip‖=ρ →
      v.im∉Y → v∉range (physicalMomentPoint a b χ) →
      let w := if tip then v else conj v
      let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
        q p a b u h R lam d ε χ c ell z
      ∃ T : D7CircleTrace (q:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (G/2)) (Real.exp G),
        d7CircleUpper T=PU w ∧ T.Pl=OuterReflection.lowerParametrixReflection PU (conj w) ∧
        ContinuousAt PU w ∧ ContinuousAt S v := by
  intro a b u h R lam ε d ell ρ Kmax G K κ rExit PU DP hClear HT HS
    hρb hR hS hCut hρ₁ hSmall hRad hStop hPhase tip v hv hy hOff w S
  have hρ : 0<ρ := by rw [←hRad true]; exact (E true).ρ_pos
  have hExit (e j : Bool) : rExit e j∈Icc 0 (Q.C₁*ρ) ∧
      ‖(D e).Z (lensRay j (rExit e j))-(E e).chart.tip‖=ρ := by
    let right := endpointLensUpper e j
    have he : endpointLensUpper e right=j := by
      cases e <;> cases j <;> rfl
    obtain ⟨h₀,h₁,h₂⟩ := actual_endpoint_profile_native_entrance E Q e right
      (hRad e) (hZ e) (hStop e (endpointLensUpper e right))
    exact ⟨⟨by simpa only [rExit,he] using h₀,by simpa only [rExit,he] using h₁⟩,
      by simpa only [rExit,he] using h₂⟩
  have hTA (e : Bool) : (E e).chart.tip=cartPoint a (if e then b else -b) := by
    rw [hTip]
    cases e <;> simp [a,b]
  have hA : (E false).chart.tip=conj (E true).chart.tip := by
    rw [hTA false,hTA true]
    apply Complex.ext <;> simp [cartPoint_re,cartPoint_im,Complex.conj_re,Complex.conj_im]
  have hSphere : ‖v-(E tip).chart.tip‖=(E tip).ρ := hv.trans (hRad tip).symm
  have hNative : ∃ j, v∈((CauchyPhysicalNativeCells.physicalSource
      (d8StoppedArcParents E M RR)) j).closedSource := by
    have hm : v∈⋃ j, ((E tip).analyticSource j).closedSource := by
      rw [(E tip).closedCarrier_eq]
      exact Or.inl (Or.inl hSphere)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    have hp : v∈⋃ k, (d8StoppedContourSource E M k).closedSource :=
      mem_iUnion_of_mem (Sum.inl (tip,j)) hj
    rw [← CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M RR)] at hp
    exact mem_iUnion.mp hp
  obtain ⟨j,hj⟩ := hNative
  obtain ⟨hw,hvI,hwI,hSlit,hOld,hplus,hminus⟩ :=
    actual_regular_native_circle_D7_sector_admission E Q F F₁ F₂ L D DC hF
      hRad hρ hA hR hS hCut hdhi hC₁ hGerm hAxis M RR Y hCross tip j hj hy hv
  have hvK : v∉curvedCut b χ := by
    intro hk
    exact hOff ((physicalMomentPoint_range_eq hEnds).symm ▸ Or.inl hk)
  obtain ⟨hwK,hNew⟩ :=
    actual_regular_circle_reflected_K_and_ray_clearance E hTA hOut hRad hEven Y hRay tip hy hvK
  have hvO := actual_regular_circle_off_actual_oblique_exits (D tip) (rExit tip) hvI (hExit tip)
  have hwO := actual_regular_circle_off_actual_oblique_exits (D true) (rExit true) hwI (hExit true)
  let DS (e : Bool) : PhysicalEndpointInverseCertificate
      (cartPoint a ((if e then 1 else -1)*b)) (L e) Q.R Q.S (dlo e) (dhi e) Q.K := hTip e ▸ D e
  have hTransport {A B : ℂ} {F₀ G₁ G₂ L₀ : ℂ→ℂ} {lo hi σ : ℝ}
      (e : A=B) (D₀ : PhysicalEndpointInverseCertificate A L₀ Q.R Q.S lo hi Q.K)
      (C₀ : Chart Q A F₀ G₁ G₂ D₀.Z D₀.Z₁ σ) :
      let D₁ : PhysicalEndpointInverseCertificate B L₀ Q.R Q.S lo hi Q.K := e ▸ D₀
      D₁.Z=D₀.Z ∧ Chart Q B F₀ G₁ G₂ D₁.Z D₁.Z₁ σ := by
    subst B
    exact ⟨rfl,C₀⟩
  have hDZ (e) : (DS e).Z=(D e).Z := (hTransport (hTip e) (D e) (DC e)).1
  have hDC (e) : Chart Q (cartPoint a ((if e then 1 else -1)*b))
      (F e) (F₁ e) (F₂ e) (DS e).Z (DS e).Z₁ (if e then 1 else -1) :=
    (hTransport (hTip e) (D e) (DC e)).2
  exact actual_stopped_H_paired_circle_fields_at_regular_point hE hXR p₇ hp hq hq₁ τ hX c hC hε hχ
    Q F F₁ F₂ L DS hDC hU hdhi hC₁ (fun e r hr => by rw [hDZ]; exact hAxis e r hr)
    rExit hM hL tip DP hClear HT HS hρb hR hS hCut.le hρ₁ hSmall
    (by rw [←hTip]; exact hv)
    (by
      change ‖w-cartPoint a b‖=ρ
      have hUpper : (E true).chart.tip=cartPoint a b := hTA true
      rw [←hUpper]
      exact hw)
    hOff hwK (fun e k => by rw [hDZ,←hTip]; exact hExit e k)
    (by simpa only [hDZ] using hvO) (by simpa only [hDZ] using hwO)
    hOld hNew (by simpa only [hDZ] using hPhase)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_circle_D7_fields_of_same_physical_calendar
