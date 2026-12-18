import Nuttall.DeficitID10ActualStoppedBoundaryOfSameNativeCircleData
import Nuttall.DeficitIActualStoppedFirstOrderRankGuards

/-! Choose one rank cutoff for the actual D7 and D9 budgets before
the coefficient vector is given. The physical contour, actual circle
banks and native density are those of the existing W constructor. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend LensEndpointActualExit LensActualEndpointSupport
open OuterLog LowerEndpointGraph RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open OuterReflection OuterPhysicalPrefactor PhysicalPhaseAdapter Airy Airy.Saddle
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem exists_actual_firstOrder_stopped_boundary_of_same_native_circle_data
    (Cbox Ebox : ℝ) (hEbox : 0≤Ebox) (Q : Scales)
    (Xr δ L dlo dhi rFix cE cM cV Ac BE BM BV Cnum Bnum : ℝ)
    (hFix : 0<rFix) (hdlo : 0<dlo) (hdhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁)
    (hSmall : 2*Q.c₁≤Q.C₁) (hU : Q.U=(10/9:ℝ)*dhi) (hL : 0≤L)
    (hcE : 0<cE) (hcM : 0<cM) (hcV : 0<cV) (hAc : 0≤Ac) (hBE : 0≤BE) (hBV : 0≤BV) :
    let β := min (min cE cM) (cV/2)
    ∃ N₀ : ℕ, 0<N₀ ∧
    (∀ n : ℕ, N₀≤n → 1/(Real.log (n:ℝ))^2<rFix) ∧
    ∀ (n : ℕ), N₀≤n → ∀ (hn : 0<n) (t : ℝ), 0≤t →
    ∀ (hX : 0<Real.pi*Real.exp (4*t))
    (E : Bool → CauchyLensEndpointAssemblyData)
    (F F₁ F₂ Lc : Bool → ℂ→ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    {p : ℕ} (hp : 0<p) {a b u h R lam ρ M : ℝ} {χ : ℝ→ℝ}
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
    (hρE : ∀ tip, (E tip).ρ=ρ) (hDepth : Q.V*Q.S≤b)
    (hTips : ∀ tip, 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hCL : (E false).chart.tip.im= -b) (hCU : (E true).chart.tip.im=b)
    (hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im)
    (hAxis : ∀ tip, ∀ r∈Icc Q.t₀ Q.t₁,
      graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im=(E tip).chart.Z (-(r:ℂ)))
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
    (hRadius : ρ=1/(Real.log (n:ℝ))^2)
    (Sasm : Set ℂ) (T₀ : ℝ→ℝ→CauchyPaddedBlocks (D8StoppedArcIndex E N W)),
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
    ((![a,b,u,h,R,lam,ε] : PhaseParameterVector)∈saddleParamDomain Cbox Ebox) →
    RightAnchor Cbox Ebox Xr →
    (χ=closedZeroCoordinate a b u h R lam ε Xr) →
    1<M →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      φ ((D true).Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ r∈Icc 0 Q.S, (D true).Z (-(r:ℂ))∈curvedCut b χ) →
    (∀ r∈Icc 0 Q.S, (D false).Z (-(r:ℂ))∈curvedCut b χ) →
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
  intro β
  obtain ⟨η,hη,HC⟩ :=
    exists_d10_actual_stopped_boundary_of_same_native_circle_data Cbox Ebox hEbox
  let Kmax₀ := Xr+endpointRMax (9/4-2*Real.log 2)
  let Gcircle := physicalSzegoValueCap δ Kmax₀
  let Kcircle := 2*Real.exp (szegoInfinityExponentCap Gcircle L)*
    Real.exp (physicalSzegoExponentCap δ Kmax₀ L)*Real.sqrt (Real.sqrt (3*endpointRMax Cbox))
  let κcircle := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
    (endpointBMin Cbox Ebox) (endpointRMax Cbox)/(Q.U*Q.V)^(3/2:ℝ)
  let bmin := endpointBMin Cbox Ebox
  let rGate := min η (min rFix bmin)
  let aL := min cE cM
  let BL := max BE BM
  have hbmin : 0<bmin := endpointBMin_pos hEbox
  have hGate : 0<rGate := lt_min hη (lt_min hFix hbmin)
  have hκ : 0<κcircle := by
    dsimp only [κcircle]
    apply div_pos
    · exact exteriorRayDecayCoeff_pos (endpointUMin_pos Cbox)
        (endpointBMin_pos hEbox) (endpointRMax_pos Cbox).le
    · exact Real.rpow_pos_of_pos (mul_pos Q.U_pos Q.V_pos) _
  have hKc : 0≤Kcircle := by
    dsimp only [Kcircle]
    positivity
  have hWc : 0≤Real.exp (Gcircle/2) := (Real.exp_pos _).le
  have hGc : 0≤Real.exp Gcircle := (Real.exp_pos _).le
  have haL : 0<aL := lt_min hcE hcM
  have hBL : 0≤BL := hBE.trans (le_max_left BE BM)
  obtain ⟨hβ,N₀,hN₀,HG⟩ :=
    exists_actual_firstOrder_stopped_rank_guards Q
      (Cnum:=Cnum) (Bnum:=Bnum) hdlo hdhi Q.c₁_pos hLarge hGate hκ hKc hWc hGc haL hcV hAc hBL hBV
  have hGateFix : rGate≤rFix :=
    (min_le_right η (min rFix bmin)).trans (min_le_left rFix bmin)
  have hGateB : rGate≤bmin :=
    (min_le_right η (min rFix bmin)).trans (min_le_right rFix bmin)
  refine ⟨N₀,hN₀,?_,?_⟩
  · intro n hn
    have h := (HG n hn (hN₀.trans_le hn) 0 le_rfl
      (mul_pos Real.pi_pos (Real.exp_pos _))).1
    obtain ⟨_,_,_,_,_,_,hρGate,_⟩ := h
    exact hρGate.trans_le hGateFix
  intro n hnN hn t ht hX E F F₁ F₂ Lc N W p hp a b u h R lam ρ M χ c D C hZ hF hChartA hTip
    hCutSlit hρE hDepth hTips hCL hCU hLower hUpper hAxis hCollarStop stop hStop₀ hStop hW
    hu hh ha hb₂ hDegree hχc hEnds hRight hχ Vm circle hCircleSign hRad hRadius Sasm T₀
  subst ρ
  intro ε d ell H U Kmax A kind probe Δ φ Z Y₂ rayRow
    w yL yU lL rL lU rU gL gU gC g lo hi Zc loSeam hiSeam rExit model middle dom cell aV
    HT HS hClearA hPhase hScale hInt hMom hDom hXr hχEq hM
    hBranch hAxisU hAxisL hLabelBook hSeamBook hHeightBook hTubeModel hTubeMiddle hCert
    hCircleM hCircle hRay hColl hRadial hMiddle hAnch hMiss
  let ρ := 1/(Real.log (n:ℝ))^2
  obtain ⟨⟨hn₁,hρ,hρR₂,hρS₂,hSmallK,hρ₁,hρGate,hρNative,hWidth,hρDepth,hCut,hClear,hPad,hWidthPar⟩,
    hBudget,hLog,hDampL,hDampV,hThreshold,hBig,hScalar⟩ := HG n hnN hn t ht hX
  have hb : bmin≤b := by
    have hb' := hDom.1.1 (1 : Fin 7)
    simpa [bmin,parameterLower] using hb'
  have hρb : ρ<b := hρGate.trans_le (hGateB.trans hb)
  have hηρ : ρ≤η := hρGate.le.trans (min_le_left _ _)
  have hρR : ρ<Q.R := by linarith only [hρ.1,hρR₂]
  have hUC : Q.U<Q.C₁ := by rw [hU]; linarith only [hLarge,hdhi]
  exact HC E Q F F₁ F₂ Lc N W hn hn₁ hp t hX c D C hZ hF hChartA hTip hCutSlit hρ hρb
    hρE hDepth hWidth hTips hCL hCU hLower hUpper hAxis hdlo hdhi hLarge hSmall hClear hCollarStop
    stop hStop₀ hStop hW hu hh ha hb₂ hDegree hχc hEnds hRight hχ Vm circle hCircleSign hRad hρR
    hUC hPad hWidthPar rfl Sasm T₀ β hβ cE cM cV Ac BE BM BV Cnum Bnum hcE hcM hBE
    HT HS hClearA hPhase hScale hInt hMom hDom hXr hχEq hηρ hρR₂.le hρS₂ hρ₁ hU hSmallK hL hM
    hBudget hBranch hAxisU hAxisL hLabelBook hSeamBook hHeightBook hTubeModel hTubeMiddle hCert
    hLog hAc hBV hDampL hDampV hThreshold hBig hCircleM hCircle hRay hColl hRadial hMiddle hAnch hMiss

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_boundary_of_same_native_circle_data
