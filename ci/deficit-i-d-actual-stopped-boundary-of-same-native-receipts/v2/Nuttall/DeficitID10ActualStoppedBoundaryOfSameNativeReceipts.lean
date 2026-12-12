import Nuttall.DeficitID10ActualStoppedBoundaryConstruction
import Nuttall.DeficitICauchyActualStoppedWGeometryOfSameNativeBudgets
import Nuttall.DeficitICauchyActualStoppedDeltaCommonCaps

/-! The actual W constructor consumes the same retained stopped
refinement and the independently established physical jump cases.
Its ordinary circle and circle `L²` inputs remain explicit. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend LensEndpointActualExit LensActualEndpointSupport
open OuterLog LowerEndpointGraph RightStripBoundary
open PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open OuterReflection PhysicalPhaseAdapter Airy Airy.Saddle
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem exists_d10_actual_stopped_boundary_of_same_native_receipts
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Lc : Bool → ℂ→ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    {n p : ℕ} (hn : 0<n) (hn₁ : 1<n) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam ρ δ M Xr L dlo dhi : ℝ} {χ : ℝ→ℝ}
    (c : Fin p→ℂ)
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lc tip) Q.R Q.S dlo dhi Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hF : ∀ tip z, F tip z=Lc tip (z-(E tip).chart.tip))
    (hChartA : ∀ tip, AnalyticOnNhd ℂ (Lc tip) (ball (0:ℂ) Q.R))
    (hTip : ∀ tip, (E tip).chart.tip=cartPoint a (sideSign tip*b))
    (hCutSlit : ∀ tip, ∀ z∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      (D tip).Z z∉curvedCut b χ)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hρE : ∀ tip, (E tip).ρ=ρ)
    (hDepth : Q.V*Q.S≤b) (hWidth : ρ<d8AxisFixedWidth Q)
    (hTips : ∀ tip, 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hCL : (E false).chart.tip.im= -b) (hCU : (E true).chart.tip.im=b)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    (hAxis : ∀ tip, ∀ r∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im=(E tip).chart.Z (-(r:ℂ)))
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁) (hSmall : 2*Q.c₁≤Q.C₁)
    (hClear : Q.V*(2*(Q.C₁*ρ))<Q.my*Q.t₀)
    (hCollarStop : ∀ tip j, ((E tip).collar j).stop=Q.C₁*ρ)
    (stop : Bool→Bool→ℝ)
    (hStop₀ : ∀ tip right, 2*(Q.C₁*ρ) ≤ stop tip right)
    (hStop : ∀ tip right, stop tip right<Q.upper)
    (hW : ∀ right tip par, (W right (.inl (tip,par))).StoppedRadialLiteral (D tip)
      (endpointLensUpper tip right) par ρ Q.c₁ Q.C₁ (stop tip right))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (n:ℝ)*lam=(p:ℝ))
    (hχc : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hχ : ∀ y∈Ioo (-b) b, DifferentiableAt ℝ χ y)
    (Vm : Option Bool→ℝ) (circle : Bool→ℝ)
    (hCircleSign : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (hRad : ∀ tip, (E tip).o=d8CircleRadial tip)
    (hρR : ρ<Q.R) (hUC : Q.U<Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidthPar : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hRadius : ρ=1/(Real.log (n:ℝ))^2)
    (Sasm : Set ℂ) (T₀ : ℝ→ℝ→CauchyPaddedBlocks (D8StoppedArcIndex E N W))
    (β : ℝ) (hβ : 0<β) (cE cM cV Ac BE BM BV Cnum Bnum : ℝ)
    (hcE : 0<cE) (hcM : 0<cM) (hBE : 0≤BE) :
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let A := d10StoppedSource E N W
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction
    let probe := d10StoppedProbe (E:=E) (N:=N) (R:=W) circle kind
    let Δ := d8ActualStoppedDelta E N W circle (F true) n a b u h R lam d ε ρ χ
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let P (tip : Bool) :=
      let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
      if tip then PU else lowerParametrixReflection PU
    let S (tip : Bool) (z : ℂ) := physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let NN (z : ℂ) := (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
    let HC (tip : Bool) (z : ℂ) :=
      if ‖z-(E tip).chart.tip‖<ρ then S tip z ᵥ* (P tip z)⁻¹ else S tip z ᵥ* (NN z)⁻¹
    let CB (tip : Bool) (τ : ℝ) (z : ℂ) :=
      if circle tip*τ=1 then S tip z ᵥ* (P tip z)⁻¹ else S tip z ᵥ* (NN z)⁻¹
    let γC := fun (tip : Bool) (θ : ℝ) => if tip then cauchyD8UpperCircle a b ρ θ else cauchyD8LowerCircle a b ρ θ
    let μC : Measure ℝ := ENNReal.ofReal ρ • volume.restrict (Ico (0:ℝ) (2*Real.pi))
    let Z (tip : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign tip) 0 s
    let Y₂ (tip : Bool) := physicalMellinY₂HeightPart n p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign tip))
    let rayRow (vR : Bool→Bool→CauchyArcL2) (tip bank : Bool) (s : ℝ) : D8Row :=
      d8ExteriorPairRow (physicalMellinExteriorRowWithY₂ n p a b u h R lam d ε χ c ell
        (Z tip (s+ρ)) (vR tip bank (s+ρ)+Y₂ tip (Z tip (s+ρ))))
    let w := d8AxisFixedWidth Q
    let yL (Z' : Bool→ℂ→ℂ) := (Z' false (-(Q.t₀:ℂ))).im
    let yU (Z' : Bool→ℂ→ℂ) := ((d8ConjugateChartFn (Z' true)) (-(Q.t₀:ℂ))).im
    let lL (Z' : Bool→ℂ→ℂ) := yL Z'+w
    let rL (Z' : Bool→ℂ→ℂ) := yL Z'+4*w
    let lU (Z' : Bool→ℂ→ℂ) := yU Z'+w
    let rU (Z' : Bool→ℂ→ℂ) := yU Z'+4*w
    let gL (Z' : Bool→ℂ→ℂ) (right : Bool) := joinedPhysical (lL Z') (rL Z')
      (yL Z'+2*w) w ρ right χ (d8ActualOldHorizontalBank Q (Z' false) false right ρ)
    let gU (Z' : Bool→ℂ→ℂ) (right : Bool) := fun y => joinedPhysical (lU Z') (rU Z')
      (yU Z'+2*w) w ρ right (fun t => χ (-t))
      (fun t => d8ActualOldHorizontalBank Q (Z' true) true right ρ (-t)) (-y)
    let gC (right : Bool) := fun y => χ y+sideSign right*ρ
    let g (Z' : Bool→ℂ→ℂ) (right : Bool) (j : Option Bool) : ℝ→ℝ := match j with
      | some false => gL Z' right
      | none => gC right
      | some true => gU Z' right
    let lo (Z' : Bool→ℂ→ℂ) (j : Option Bool) : ℝ := match j with
      | some false => lL Z'
      | none => rL Z'
      | some true => -rU Z'
    let hi (Z' : Bool→ℂ→ℂ) (j : Option Bool) : ℝ := match j with
      | some false => rL Z'
      | none => -rU Z'
      | some true => -lU Z'
    let Zc := fun tip => (D tip).Z
    let loSeam := d8ActualStoppedLensSeam E Q false
    let hiSeam := d8ActualStoppedLensSeam E Q true
    let rExit := fun (tip j : Bool) => ((E tip).collar j).start
    let model := fun tip j => modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j
    let middle := fun right => graphPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right) ''
      Icc loSeam hiSeam
    let dom := U \ curvedCut b χ
    let cell (c₀ B₀ : ℝ) (AS : CauchyAnalyticSource) : Prop :=
      AEStronglyMeasurable (fun s => d8ActualMellinLipDelta n a b u h R lam d ε χ (AS.point s))
        (volume.restrict AS.support) ∧
      (∀ᵐ s ∂volume.restrict AS.support, AS.point s ∈ dom ∧
        ‖d8ActualMellinLipDelta n a b u h R lam d ε χ (AS.point s)‖ ≤
          (B₀/Real.sqrt ρ)*Real.exp (-((n:ℝ)*c₀*ρ^(3/2:ℝ))))
    let aL := min cE cM
    let BL := max BE BM
    let aV := cV*ε
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) →
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a)) →
    128≤d*a → PhaseData a b u h R lam ε →
    (2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight n t d)) →
    (let γ := physicalMomentPoint a b χ
     let f := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
       (physicalMellinExpWeight n d ε)
     ∀ j < p, Integrable (fun y => (γ y)^j*f y) ∧ (∫ y, (γ y)^j*f y)=0) →
    (∀ tip (i : Fin 24), ∀ᵐ s ∂volume.restrict ((E tip).support (.inl i)),
      (∀ τ : ℝ, τ=1 ∨ τ= -1 →
        Tendsto (fun r : ℝ => HC tip ((E tip).point (.inl i) s+
          ((((circle tip*τ)*r:ℝ):ℂ)*Complex.I)*(E tip).velocity (.inl i) s))
          (𝓝[>] (0:ℝ)) (𝓝 (CB tip τ ((E tip).point (.inl i) s)))) ∧
      CB tip 1 ((E tip).point (.inl i) s)=CB tip (-1) ((E tip).point (.inl i) s) ᵥ*
        (actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip)
          (decide (circle tip=1)) ((E tip).point (.inl i) s)+1)) →
    (∀ tip, MemLp (fun θ : ℝ => S tip (γC tip θ) ᵥ* (P tip (γC tip θ))⁻¹) 2 μC ∧
      MemLp (fun θ : ℝ => S tip (γC tip θ) ᵥ* physicalMellinOuterModelInv a b d χ (γC tip θ)) 2 μC) →
    (∀ right, D8StoppedLipLabelCarriers (N right) (Zc false) (Zc true) ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL Zc right) (gC right) (gU Zc right) (lL Zc) (rL Zc) (-rU Zc) (-lU Zc)) →
    (∀ right,
      Zc false (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper false right) (stop false right)) =
        graphPoint (gL Zc right) (lL Zc) ∧
      Zc true (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper true right) (stop true right)) =
        graphPoint (gU Zc right) (-lU Zc)) →
    (∀ right j, CauchyPhysicalGraphHeightBudget (W right (.inr j)).parentPoint
      (g Zc right j) (W right (.inr j)).parentLength (lo Zc j) (hi Zc j) (Vm j)) →
    (∀ tip j, ∀ z∈model tip j, (D tip).Z z∈U) →
    (∀ right, ∀ z∈middle right, z∈U \ curvedCut b χ) →
    D8StoppedArcMatrixCertificate E N W circle kind ((Cnum^2*Bnum)*(ρ^2)⁻¹) T₀ →
    1≤Real.log (n:ℝ) → 0≤Ac → 0≤BV →
    β/Real.log (n:ℝ)≤aL → β/Real.log (n:ℝ)≤aV →
    40320≤β*Real.log (n:ℝ) →
    87178291200*(2*Real.sqrt 2*(Cnum^2*Bnum)*d9JumpConstant Ac Ac BL BV)≤(Real.log (n:ℝ))^2 →
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun s : ℝ =>
        actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip) (decide (circle tip=1))
          (((E tip).analyticSource (.inl j)).point s))
        (volume.restrict ((E tip).analyticSource (.inl j)).support)) →
    (∀ tip : Bool, ∀ j : Fin 24, ∀ᵐ s ∂volume.restrict ((E tip).support (.inl j)),
      ‖actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip) (decide (circle tip=1))
        ((E tip).point (.inl j) s)‖ ≤ Ac/((n:ℝ)*ρ^2)) →
    (∀ tip : Bool, ∀ t ∈ Ioi ρ,
      let σ := physicalMellinBankSign tip
      ‖physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d))
          a b u h R lam ε σ d (n:ℝ) t‖ ≤
        (BV/Real.sqrt ρ)*Real.exp (-((n:ℝ)*aV*ρ^(3/2:ℝ)))) →
    (∀ tip j : Bool, cell cE BE ((E tip).analyticSource (.inr (some j)))) →
    (∀ (bank tip par : Bool)
        (k : Fin (d8StoppedArcParents E N W (.inr (bank,.inl (tip,par)))).count),
      cell cE BE (A ⟨.inr (bank,.inl (tip,par)),k⟩)) →
    (∀ (bank : Bool) (j : Option Bool)
        (k : Fin (d8StoppedArcParents E N W (.inr (bank,.inr j))).count),
      cell cM BM (A ⟨.inr (bank,.inr j),k⟩)) →
    (∀ i j, i≠j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s∉(A j).closedSource) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ r in 𝓝[>] (0:ℝ), probe τ r i s∉Sasm) →
    ∃ (vR : Bool→Bool→CauchyArcL2) (κ : ℕ→ℝ)
      (J : D10NativeBoundaryData E N W (n:ℝ) ρ β Sasm H),
      D8ExteriorNativeSequence (fun tip => A (d8NativeExteriorRayIndex E N W tip))
        (fun tip => d10StoppedOrientation circle kind (d8NativeExteriorRayIndex E N W tip))
        H κ (rayRow vR) (fun tip => Δ (d8NativeExteriorRayIndex E N W tip)) ∧
      J.circle=circle ∧ J.kind=kind ∧ J.T=T₀ ∧ J.κ=κ ∧
      J.Hplus=d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) true ∧
      J.Hminus=d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) false ∧ J.Δ=Δ := by
  intro ε d ell H U Kmax A kind probe Δ φ P S NN HC CB γC μC Z Y₂ rayRow
    w yL yU lL rL lU rU gL gU gC g lo hi Zc loSeam hiSeam rExit model middle dom cell aL BL aV
    HT HS hClearA hPhase hScale hInt hMom hCircleOrd hCircleLp
    hLabelBook hSeamBook hHeightBook hTubeModel hTubeMiddle hCert
    hLog hAc hBV haL haV hThreshold hBig hCircleM hCircle hRay hColl hRadial hMiddle hAnch hMiss
  have CU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true) (Zc true) (D true).Z₁ 1 := by
    simpa [Zc,LensHorizontalOverlap.sideSign] using C true
  have CL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false) (Zc false) (D false).Z₁ (-1) := by
    simpa [Zc,LensHorizontalOverlap.sideSign] using C false
  obtain ⟨hJ,hLabels,hGeo,hStopHeight,hOrder⟩ :=
    d8ActualStopped_W_geometry_of_sameNativeBudgets E Q F F₁ F₂ Zc
      (fun tip => (D tip).Z₁) CU CL hZ hCU hCL hDepth N W (stop false) (stop true) Vm
      (ρ:=ρ) (χ:=χ) hLabelBook hSeamBook hHeightBook
  have hStopHeight' (tip right : Bool) :
      ((E tip).chart.Z
        (LensEndpointAngles.lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right)
          (stop tip right))).im = d8ActualStoppedLensSeam E Q tip := by
    cases tip
    · exact hStopHeight false right
    · exact hStopHeight true right
  have hd : 0 < d := by
    by_contra! hd
    have h := mul_nonpos_of_nonpos_of_nonneg hd hPhase.a_nonneg
    linarith only [h,hClearA]
  obtain ⟨_,hBL,hCases,hMeas⟩ :=
    d8ActualStoppedDelta_boundary_of_endpoint_middle_and_ray_fields E N W circle (F true)
      n a b u h R lam d ε ρ χ cE cM cV Ac BE BM BV M HS hu hρ.1 hd hClearA hcE hcM hBE
      hCircleM hCircle hRay hColl hRadial hMiddle
  exact exists_d10_actual_stopped_boundary_of_same_physical_data
    E Q F F₁ F₂ Lc N W hn hn₁ hp t hX c D C hZ hF hChartA hTip hCutSlit hρ hρb hρE hDepth hWidth
    hOrder hTips hCL hCU hLower hUpper hAxis hdlo hdhi hLarge hSmall hClear hCollarStop
    stop hStop₀ hStop hStopHeight' hW hu hh ha hb₂ hDegree hχc hEnds hRight hχ (fun _ => Vm) circle
    hCircleSign hRad hρR hUC hPad hWidthPar hRadius Sasm T₀ β hβ aL aV Ac Ac BL BV Cnum Bnum
    HT HS hClearA hPhase hScale hInt hMom hCircleOrd hCircleLp hJ hLabels hTubeModel hTubeMiddle hGeo
    hCert hLog hAc hBL hBV haL haV hThreshold hBig hCases hMeas hAnch hMiss

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_d10_actual_stopped_boundary_of_same_native_receipts
