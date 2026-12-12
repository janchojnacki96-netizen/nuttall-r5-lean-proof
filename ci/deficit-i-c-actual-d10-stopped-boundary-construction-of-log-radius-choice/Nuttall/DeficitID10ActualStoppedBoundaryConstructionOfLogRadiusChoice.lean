import Nuttall.DeficitICauchyActualStoppedLipPhysicalBoundaryInputs
import Nuttall.DeficitICauchyActualStoppedHCircleBoundaryInput
import Nuttall.DeficitICauchyActualStoppedHNativeRaysAtRadius
import Nuttall.DeficitID10ActualMomentSourceContinuationOfRadius

/-! Actual non-representation D10 data on one physical stopped contour.
The checked two exterior rays at the supplied manuscript radius choose a
single positive normal sequence.
The same sequence is used by the physical circles and all finite lips,
then the literal physical Δ and D10 row dispatcher are used. No density
formula or global Cauchy representation is asserted. The positive D9
slack β is independent of the physical half-height b. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend LensEndpointActualExit LensActualEndpointSupport
open OuterLog LowerEndpointGraph RightStripBoundary
open OuterReflection PhysicalPhaseAdapter Airy Airy.Saddle
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem exists_d10_actual_stopped_boundary_of_same_physical_data_of_log_radius_choice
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
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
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
    (hStopHeight : ∀ tip right, ((E tip).chart.Z
      (lensHorizontal (Q.c₁*ρ) (endpointLensUpper tip right) (stop tip right))).im =
      d8ActualStoppedLensSeam E Q tip)
    (hW : ∀ right tip par, (W right (.inl (tip,par))).StoppedRadialLiteral (D tip)
      (endpointLensUpper tip right) par ρ Q.c₁ Q.C₁ (stop tip right))
    (hu : 0<u) (hh : 0<h) (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (n:ℝ)*lam=(p:ℝ))
    (hχc : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hχ : ∀ y∈Ioo (-b) b, DifferentiableAt ℝ χ y)
    (heightV : Bool→Option Bool→ℝ) (circle : Bool→ℝ)
    (hCircleSign : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (hRad : ∀ tip, (E tip).o=d8CircleRadial tip)
    (hρR : ρ<Q.R) (hUC : Q.U<Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidthPar : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hRadius : ρ=1/(Real.log (n:ℝ))^2 ∨ ρ=1/(Real.log (n:ℝ))^3)
    (Sasm : Set ℂ) (T₀ : ℝ→ℝ→CauchyPaddedBlocks (D8StoppedArcIndex E N W))
    (β : ℝ) (hβ : 0<β) (aL aV Ap Am BL BV Cnum Bnum : ℝ) :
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
    let yL := ((E false).chart.Z (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn (E true).chart.Z) (-(Q.t₀:ℂ))).im
    let lL := yL+w
    let aL' := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let g (right : Bool) (j : Option Bool) : ℝ→ℝ := match j with
      | some false => joinedPhysical lL rL aL' w ρ right χ
        (d8ActualOldHorizontalBank Q (E false).chart.Z false right ρ)
      | none => fun y => χ y+sideSign right*ρ
      | some true => fun y => joinedPhysical lU rU aU w ρ right (fun y => χ (-y))
        (fun y => d8ActualOldHorizontalBank Q (E true).chart.Z true right ρ (-y)) (-y)
    let lo (j : Option Bool) : ℝ := match j with
      | some false => lL
      | none => rL
      | some true => -rU
    let hi (j : Option Bool) : ℝ := match j with
      | some false => rL
      | none => -rU
      | some true => -lU
    let loSeam := d8ActualStoppedLensSeam E Q false
    let hiSeam := d8ActualStoppedLensSeam E Q true
    let rExit := fun (tip j : Bool) => ((E tip).collar j).start
    let model := fun tip j => modelSupport ρ Q.c₁ Q.C₁ (rExit tip j) Q.upper j
    let middle := fun right =>
      graphPoint (d8LipMiddleAbscissa rL (-rU) (g right (some false)) (g right none)
        (g right (some true))) '' Icc loSeam hiSeam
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
    (∀ right, D8LipMiddleData (g right (some false)) (g right none) (g right (some true))
      loSeam rL (-rU) hiSeam) →
    (∀ right, D8StoppedLipLabelCarriers (N right) (D false).Z (D true).Z ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (g right (some false)) (g right none) (g right (some true)) loSeam rL (-rU) hiSeam) →
    (∀ tip j, ∀ z∈model tip j, (D tip).Z z∈U) →
    (∀ right, ∀ z∈middle right, z∈U \ curvedCut b χ) →
    (∀ right j, let W' := W right (.inr j)
      CauchyPhysicalGraphHeightBudget W'.parentPoint (g right j) W'.parentLength (lo j) (hi j)
        (heightV right j)) →
    D8StoppedArcMatrixCertificate E N W circle kind ((Cnum^2*Bnum)*(ρ^2)⁻¹) T₀ →
    1≤Real.log (n:ℝ) → 0≤Ap → 0≤BL → 0≤BV →
    β/Real.log (n:ℝ)≤aL → β/Real.log (n:ℝ)≤aV →
    40320≤β*Real.log (n:ℝ) →
    87178291200*(2*Real.sqrt 2*(Cnum^2*Bnum)*d9JumpConstant Ap Am BL BV)≤(Real.log (n:ℝ))^2 →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support, d9FourJumpBounds (n:ℝ) ρ aL aV Ap Am BL BV ‖Δ i s‖) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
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
    w yL yU lL aL' rL lU aU rU g lo hi loSeam hiSeam rExit model middle HT HS
    hClearA hPhase hScale hInt hMom hCircleOrd hCircleLp hJ hLabels hTubeModel hTubeMiddle hGeo
    hCert hLog hAp hBL hBV haL haV hThreshold hBig hCases hMeas hAnch hMiss
  have hRayTip (tip : Bool) : (E tip).chart.tip=cauchyD8CircleCenter a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> apply Complex.ext <;> simp [cauchyD8CircleCenter,cartPoint,sideSign]
  have hCircleTip (tip : Bool) : (E tip).chart.tip=d8CircleCenter a b tip := by
    rw [hRayTip tip]
    cases tip <;> apply Complex.ext <;> simp [d8CircleCenter,cauchyD8CircleCenter]
  have hOut (tip : Bool) : (E tip).o=if tip then Complex.I else -Complex.I := by
    rw [hRad tip]
    cases tip <;> simp [d8CircleRadial]
  have hCC (tip : Bool) : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (E tip).chart.Z (D tip).Z₁ (sideSign tip) := by
    rw [hZ tip]
    exact C tip
  have hLiteralMom : D10LiteralMomentZero n p a b d ε χ c := fun j hj => hMom j hj
  have hDensity : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight n d ε)) := by
    simpa only [pow_zero,one_mul] using (hMom 0 hp).1
  have hFar :=
    (actual_mellin_raw_density_and_far_field_of_literal_moments_of_radius
      (ρ:=ρ) (M:=M) hn hp t hX c hρ.1.le HT HS hClearA hLiteralMom).2
  obtain ⟨vR,κ,hκ,hRays⟩ := actual_mellin_stoppedH_nativeRays_same_sequence_and_verticalDelta_at_radius
    E N W circle kind Q F F₁ F₂ (fun tip => (D tip).Z₁) hCC hn hp t hX hDegree c hRayTip hOut
    hρE hρ hSmall hPad hWidthPar hOrder hPhase hScale HT HS hDensity hFar
  have hC₁ : 0<Q.C₁ := (by linarith only [Q.c₁_pos] : 0<2*Q.c₁).trans_le hSmall
  have hρC : 0<Q.C₁*ρ := mul_pos hC₁ hρ.1
  have hUpperQ : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hCutρ : Q.C₁*ρ≤Q.S := by
    have h := (hStop₀ false false).trans_lt ((hStop false false).trans hUpperQ)
    linarith only [h,hρC]
  have hSep (tip : Bool) : 2*ρ<‖(E tip).chart.tip-(E (!tip)).chart.tip‖ :=
    (mul_lt_mul_of_pos_left hρb (by norm_num : (0:ℝ)<2)).trans_le (hTips tip)
  have hγ (tip : Bool) (θ : ℝ) :
      γC tip θ=(if tip then cauchyD8UpperCircle a b ρ else cauchyD8LowerCircle a b ρ) θ := by
    cases tip <;> rfl
  have hCircleK (tip : Bool) := d8ActualStoppedH_circle_input_of_ordinary
    E Q F F₁ F₂ (fun tip => (D tip).Z₁) n p a b u h R lam d ε ρ χ c ell tip circle (hCC tip)
    (hCircleTip tip) (hRad tip) hρ.1 hρE hρR hWidth hLower hUpper hOrder (hSep tip) hUC hCutρ
    κ hκ (hCircleOrd tip)
    (by simpa only [S,P,φ,μC,hγ] using (hCircleLp tip).1)
    (by simpa only [S,μC,hγ] using (hCircleLp tip).2)
  have hLips := d8ActualStoppedLip_inputs_of_same_physical_supports (R:=R) (lam:=lam)
    E Q F F₁ F₂ Lc N W hn t hX c D C hZ hF hChartA hTip hCutSlit hρ hρb hρE hDepth hWidth hOrder
    hTips hCL hCU hLower hUpper hAxis hdlo hdhi hLarge hSmall hClear hCollarStop stop hStop₀ hStop
    hStopHeight hW hu hh ha hb₂ hDegree hχc hEnds hRight hχ HT HS heightV κ hκ rfl hClearA hPhase
    hInt hJ hLabels hTubeModel hTubeMiddle hGeo
  obtain ⟨hFin,hPlus,hMinus,hJump⟩ := d8ActualStoppedBankRow_native_trace_fields
    E N W Q F circle n p a b u h R lam d ε ρ χ c ell κ (rayRow vR)
    hRays hCircleK hLips.1 (fun right j k => by
      rcases j with ⟨tip,par⟩|j
      · exact hLips.2 right (.inl (tip,par)) k
      · exact hLips.2 right (.inr j) k)
  let B : D10NativeBoundaryData E N W (n:ℝ) ρ β Sasm H := {
    circle := circle
    kind := kind
    hCircle := hCircleSign
    T := T₀
    aL := aL
    aV := aV
    Ap := Ap
    Am := Am
    BL := BL
    BV := BV
    C := Cnum
    B := Bnum
    certificate := hCert
    hq := by exact_mod_cast hn
    hL := hLog
    hb := hβ
    hAp := hAp
    hBL := hBL
    hBV := hBV
    hradius := hRadius
    haL := haL
    haV := haV
    hthreshold := hThreshold
    hlarge := hBig
    κ := κ
    hκ := hκ
    Hplus := d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) true
    Hminus := d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) false
    Δ := Δ
    hCases := hCases
    hAnch := hAnch
    hMiss := hMiss
    hFin := hFin
    hMeas := hMeas
    hPlus := hPlus
    hMinus := hMinus
    hJump := hJump }
  exact ⟨vR,κ,B,hRays,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_d10_actual_stopped_boundary_of_same_physical_data_of_log_radius_choice
