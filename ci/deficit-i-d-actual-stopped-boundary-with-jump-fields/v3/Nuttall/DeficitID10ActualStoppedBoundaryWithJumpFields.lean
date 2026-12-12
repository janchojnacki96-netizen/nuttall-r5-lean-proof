import Nuttall.DeficitID10ActualFirstOrderStoppedBoundary
import Nuttall.DeficitID10ActualFirstOrderStoppedJumpFields

/-! Apply the checked quantitative W to the unchanged original
native contour, constructing its eight jump inputs first. All
rank and radius cuts precede the physical point and coefficient. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation
open LensEndpointAngles LensGlobalBlend LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open OuterLog LowerEndpointGraph RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds EndpointPositivity
open PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open OuterReflection OuterPhysicalPrefactor PhysicalPhaseAdapter Airy Airy.Saddle
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

set_option autoImplicit false

private theorem d10StoppedW_recenter {A B : ℂ} {F : ℂ→ℂ} {r s dlo dhi K : ℝ}
    (h : A = B) (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate B F r s dlo dhi K,
      D'.Z = D.Z ∧ D'.Z₁ = D.Z₁ := by
  subst B
  exact ⟨D,rfl,rfl⟩

/-- The exact W result for one coefficient, with the same native
source, circle orientation, common sequence and literal H. -/
def D10StoppedBoundaryAtCoefficient
    (Q : Scales) (n p : ℕ) (a b u h R lam d ε ρ β : ℝ) (χ : ℝ → ℝ) (ell : ℂ)
    (E : Bool → CauchyLensEndpointAssemblyData) (F : Bool → ℂ → ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    (circle : Bool → ℝ) (Sasm : Set ℂ) (T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W))
    (c : Fin p → ℂ) : Prop :=
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    let A := d10StoppedSource E N W
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction

    let Δ := d8ActualStoppedDelta E N W circle (F true) n a b u h R lam d ε ρ χ
    let Z (tip : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign tip) 0 s
    let Y₂ (tip : Bool) := physicalMellinY₂HeightPart n p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign tip))
    let rayRow (vR : Bool→Bool→CauchyArcL2) (tip bank : Bool) (s : ℝ) : D8Row :=
      d8ExteriorPairRow (physicalMellinExteriorRowWithY₂ n p a b u h R lam d ε χ c ell
        (Z tip (s+ρ)) (vR tip bank (s+ρ)+Y₂ tip (Z tip (s+ρ))))
    ∃ (vR : Bool→Bool→CauchyArcL2) (κ : ℕ→ℝ)
      (J : D10NativeBoundaryData E N W (n:ℝ) ρ β Sasm H),
      D8ExteriorNativeSequence (fun tip => A (d8NativeExteriorRayIndex E N W tip))
        (fun tip => d10StoppedOrientation circle kind (d8NativeExteriorRayIndex E N W tip))
        H κ (rayRow vR) (fun tip => Δ (d8NativeExteriorRayIndex E N W tip)) ∧
      J.circle=circle ∧ J.kind=kind ∧ J.T=T₀ ∧ J.κ=κ ∧
      J.Hplus=d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) true ∧
      J.Hminus=d8ActualStoppedBankRow E N W F circle n p a b u h R lam d ε ρ χ c ell (rayRow vR) false ∧ J.Δ=Δ

/-- The physical budget and tube results have no coefficient input.
Only the final continuation uses the literal coefficient moments. -/
def D10StoppedBoundaryReceiptsAtPoint
    (Q : Scales) (n p : ℕ) (t a b u h R lam d ε ρ β : ℝ) (χ : ℝ → ℝ) (ell : ℂ)
    (Cbox Ebox δ Kmax L M : ℝ)
    (E : Bool → CauchyLensEndpointAssemblyData) (F : Bool → ℂ → ℂ)
    (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
    (Zc : Bool → ℂ → ℂ) (circle : Bool → ℝ) (Sasm : Set ℂ)
    (T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W)) : Prop :=
    let Gcap := physicalSzegoValueCap δ Kmax
    let bmin := endpointBMin Cbox Ebox
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    (let Kc := 2*Real.exp (szegoInfinityExponentCap Gcap L)*
       Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax Cbox))
     let κc := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
       bmin (endpointRMax Cbox)/(Q.U*Q.V)^(3/2:ℝ)
     D7CircleBudget (n:ℝ) ρ κc ε Q.V⁻¹ Kc (Real.exp (Gcap/2)) (Real.exp Gcap)) ∧
    (∀ tip j, ∀ l ∈ modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j,
      Zc tip l ∈ U) ∧
    (∀ right, ∀ z ∈ graphPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right) ''
      Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      z ∈ U \ curvedCut b χ) ∧
    (∀ c : Fin p → ℂ,
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight n t d)) →
    (let γ := physicalMomentPoint a b χ
     let f := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight n d ε)
     ∀ j < p, Integrable (fun y => (γ y)^j*f y) ∧ (∫ y, (γ y)^j*f y)=0) →
    D10StoppedBoundaryAtCoefficient Q n p a b u h R lam d ε ρ β χ ell E F N W circle Sasm T₀ c)

private theorem d10StoppedW_tipSeparation (E : Bool → CauchyLensEndpointAssemblyData)
    {b : ℝ} (hCL : (E false).chart.tip.im = -b) (hCU : (E true).chart.tip.im = b)
    (tip : Bool) : 2*b ≤ ‖(E tip).chart.tip-(E (!tip)).chart.tip‖ := by
  have H' := Complex.abs_im_le_norm ((E tip).chart.tip-(E (!tip)).chart.tip)
  cases tip
  · simp only [Bool.not_false,Complex.sub_im,hCL,hCU] at H'
    exact (by linarith only [neg_le_abs (-(b)-b)] : 2*b ≤ |-(b)-b|).trans H'
  · simp only [Bool.not_true,Complex.sub_im,hCU,hCL] at H'
    exact (by linarith only [le_abs_self (b-(-b))] : 2*b ≤ |b-(-b)|).trans H'

private theorem d10StoppedW_endpointBankInvolution (tip j : Bool) :
    endpointLensUpper tip (endpointLensUpper tip j) = j := by
  cases tip <;> cases j <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields_and_receipts
    (Q : Scales) (Xr δ L M dlo dhi rFix Cnum Bnum : ℝ)
    (hFix : 0 < rFix) (hL : 0 ≤ L) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hU : Q.U = (10/9:ℝ)*dhi) (hV : Q.V = ((8/9:ℝ)*dlo)⁻¹)
    (hME : 2*Q.V*Q.C₁ < M) (hMM : max (Q.c₁/Q.m) 1 < M) :
    let Cbox := (9/4:ℝ)-2*Real.log 2
    let Ebox := mellinEpsilonUpper 1400
    let bmin := endpointBMin Cbox Ebox
    let Kmax := Xr+endpointRMax Cbox
    let Gcap := physicalSzegoValueCap δ Kmax
    let cE := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    let cV := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
      bmin (endpointRMax Cbox)/4
    RightAnchor Cbox Ebox Xr →
    ∃ cM > 0, ∃ N₀ : ℕ, 0 < N₀ ∧
    (∀ n : ℕ, N₀ ≤ n → 1/(Real.log (n:ℝ))^2 < rFix) ∧
    let β := min (min cE cM) (cV/2)
    ∀ (n : ℕ), N₀ ≤ n → ∀ (hn : 0 < n) (t : ℝ), 0 ≤ t →
    ∀ (hX : 0 < thetaScale t) (p : ℕ) (hp : 0 < p) (a b u h R : ℝ),
    let lam := (p:ℝ)/(n:ℝ)
    let ε := (mellinW n (thetaScale t) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let ρ := 1/(Real.log (n:ℝ))^2
    let par : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
    let χ := supportCut par Xr
    let ell := upperVerticalGConstant a u h R lam ε
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let Lc := fun tip : Bool => supportChart par (sideSign tip)
    ∀ (E : Bool → CauchyLensEndpointAssemblyData) (F F₁ F₂ : Bool → ℂ → ℂ)
      (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
      (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lc tip) Q.R Q.S dlo dhi Q.K)
      (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
      (hZ : ∀ tip, (E tip).chart.Z = (D tip).Z)
      (hF : ∀ tip z, F tip z = Lc tip (z-(E tip).chart.tip))
      (hChartA : ∀ tip, AnalyticOnNhd ℂ (Lc tip) (ball (0:ℂ) Q.R))
      (hTip : ∀ tip, (E tip).chart.tip = supportTip par (sideSign tip))
      (hCutSlit : ∀ tip, ∀ z ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
        (D tip).Z z ∉ curvedCut b χ)
      (hρE : ∀ tip, (E tip).ρ = ρ) (hDepth : Q.V*Q.S ≤ b)
      (hAxis : ∀ (tip : Bool) (r : ℝ), r ∈ Icc Q.t₀ Q.t₁ →
        graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im = (E tip).chart.Z (-(r:ℂ)))
      (stop : Bool → Bool → ℝ)
      (hStop₀ : ∀ tip right, 2*(Q.C₁*ρ) ≤ stop tip right)
      (hStop : ∀ tip right, stop tip right < Q.upper)
      (hW : ∀ right tip par', (W right (.inl (tip,par'))).StoppedRadialLiteral (D tip)
        (endpointLensUpper tip right) par' ρ Q.c₁ Q.C₁ (stop tip right))
      (hχc : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
      (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
      (hχ : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
      (Vm : Option Bool → ℝ) (circle : Bool → ℝ)
      (hCircleSign : ∀ tip, circle tip=1 ∨ circle tip= -1)
      (hRad : ∀ tip, (E tip).o = d8CircleRadial tip)
      (Sasm : Set ℂ) (T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W)),
    let A := d10StoppedSource E N W
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction
    let probe := d10StoppedProbe (E:=E) (N:=N) (R:=W) circle kind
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
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) →
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ) Gcap
      χ (deriv χ) (weightLog d) U (physicalWeightLogDomain d) (physicalSzegoGuard a)) →
    128 ≤ d*a →
    (2/R = 1+ε*(Real.log u+1-Cbox)) →
    (hDom : par ∈ saddleParamDomain Cbox Ebox) →
    (∀ l ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ ((D true).Z l) = -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ (tip : Bool) (r : ℝ), r ∈ Icc 0 Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ) →
    (∀ tip right : Bool,
      let j := endpointLensUpper tip right
      let B := (E tip).collar j
      0 < B.start ∧ B.start < Q.C₁*ρ ∧ B.start ≤ Q.S ∧ B.stop = Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay j B.start)-supportTip par (sideSign tip)‖ = ρ ∧
      B.point '' Icc 0 B.len =
        (fun r => (D tip).Z (lensRay j r)) '' Icc B.start (Q.C₁*ρ) ∧
      (∀ r ∈ Icc 0 Q.S, r < B.start →
        ‖(D tip).Z (lensRay j r)-supportTip par (sideSign tip)‖ < ρ) ∧
      (∀ r ∈ Icc 0 Q.S, B.start < r →
        ρ < ‖(D tip).Z (lensRay j r)-supportTip par (sideSign tip)‖) ∧
      (∀ l ∈ modelSupport ρ Q.c₁ Q.C₁ B.start Q.upper j,
        (D tip).Z l ∉ curvedCut b χ ∧
        cE*ρ^(3/2:ℝ) ≤ (physicalSupportPhase par Xr ((D tip).Z l)).re ∧
        ∀ z : ℝ, 0 ≤ z →
          ‖Complex.exp ((-(z:ℝ):ℂ)*physicalSupportPhase par Xr ((D tip).Z l))‖ ≤
            Real.exp (-(z*cE*ρ^(3/2:ℝ))))) →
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
    D8StoppedArcMatrixCertificate E N W circle kind ((Cnum^2*Bnum)*(ρ^2)⁻¹) T₀ →
    (∀ i j, i≠j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s∉(A j).closedSource) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ r in 𝓝[>] (0:ℝ), probe τ r i s∉Sasm) →
    D10StoppedBoundaryReceiptsAtPoint Q n p t a b u h R lam d ε ρ β χ ell Cbox Ebox δ Kmax L M
      E F N W Zc circle Sasm T₀ := by
  intro Cbox Ebox bmin Kmax Gcap cE cV hXr
  let BM := physicalLensJumpPrefactor δ Kmax L 1
  let BV := verticalOuterUniformConstant (szegoInfinityExponentCap Gcap L)
    (endpointRMax Cbox) (endpointRMax Cbox) (endpointRMax Cbox)
  let Ac := d8ActualNativeCircleJumpCap Q Cbox δ Kmax L
  have hEbox : 0 ≤ Ebox := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨hcE,hBM,hcV,hBV,hAc,η,hη,s,hs,cM,hcM,Nv,hNv,HJ⟩ :=
    exists_actual_firstOrder_stopped_jump_fields Q Xr δ L M dlo dhi hL hdlo hdhi
      hSmall hLarge hU hV hME hMM hXr
  obtain ⟨Nw,hNw,hWρ,HW⟩ :=
    exists_actual_firstOrder_stopped_boundary_of_same_native_circle_data Cbox Ebox hEbox Q
      Xr δ L dlo dhi rFix cE cM cV Ac BM BM BV Cnum Bnum
      hFix hdlo hdhi hLarge hSmall hU hL hcE hcM hcV hAc hBM hBV
  let κc := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
    bmin (endpointRMax Cbox)/(Q.U*Q.V)^(3/2:ℝ)
  let Kc := 2*Real.exp (szegoInfinityExponentCap Gcap L)*
    Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*endpointRMax Cbox))
  have hbmin : 0 < bmin := endpointBMin_pos hEbox
  have hκc : 0 < κc := by
    dsimp only [κc]
    exact div_pos (exteriorRayDecayCoeff_pos (endpointUMin_pos Cbox) hbmin (endpointRMax_pos Cbox).le)
      (Real.rpow_pos_of_pos (mul_pos Q.U_pos Q.V_pos) _)
  have hKc : 0 ≤ Kc := by dsimp only [Kc]; positivity
  obtain ⟨Nc,hNc,HCirc⟩ := exists_actual_firstOrder_d7_circle_budget
    (c:=Q.V⁻¹) hκc (inv_pos.mpr Q.V_pos) hKc (Real.exp_pos (Gcap/2)).le (Real.exp_pos Gcap).le
  let M₀ := max (Q.c₁/Q.m) 1
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hM : 1 < M := (le_max_right (Q.c₁/Q.m) 1).trans_lt hMM
  let rMid := d8MiddleNormalizedHeightMargin Cbox Q*bmin
  let rScale := (s/2)/M₀
  let rJ := min η (min bmin (min rMid rScale))
  have hrJ : 0 < rJ := lt_min hη (lt_min hbmin
    (lt_min (mul_pos (d8MiddleNormalizedHeightMargin_pos Cbox Q) hbmin)
      (div_pos (half_pos hs) hM₀)))
  obtain ⟨Nr,Hr⟩ := eventually_atTop.1
    (eventually_actual_firstOrder_stopped_radius_guards Q hdlo hdhi Q.c₁_pos hLarge hrJ)
  let N₀ := max Nw (max Nv (max Nc Nr))
  have hwN : Nw ≤ N₀ := le_max_left _ _
  have hvN : Nv ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hcN : Nc ≤ N₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrN : Nr ≤ N₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨cM,hcM,N₀,hNw.trans_le hwN,fun n hn => hWρ n (hwN.trans hn),?_⟩
  intro β n hnN hn t ht hX p hp a b u h R lam ε d ρ par χ ell U φ Lc
    E F F₁ F₂ N W D DC hZ hF hChartA hTip hCutSlit hρE hDepth hAxis
    stop hStop₀ hStop hW hχc hEnds hRight hχ Vm circle hCircleSign hRad Sasm T₀
    A kind probe w yL yU lL rL lU rU gL gU gC g lo hi Zc
    HT HS hda hSolve hDom hBranch hAxes hBank hLabels hSeams hHeight hMatrix hAnch hMiss
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := inv_pos.mpr (mellinW_spec hn hX).1
  have hDegree : (n:ℝ)*lam = (p:ℝ) := by dsimp only [lam]; field_simp [hnR.ne']
  have hPhase : PhaseData a b u h R lam ε := (saddleParamDomain_inputs hEbox hDom).1
  obtain ⟨_,hρ,hρR,hρS,hSmallK,hρ₁,hρJ,_,_,_,hCutρ,_,_,_⟩ := Hr n (hrN.trans hnN)
  have hb : bmin ≤ b := by
    have H' := hDom.1.1 (1 : Fin 7)
    simpa [bmin,parameterLower,par] using H'
  have hρη : ρ ≤ η := hρJ.le.trans (min_le_left _ _)
  have hρb : ρ ≤ b := hρJ.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans hb))
  have hρMid : ρ ≤ rMid := hρJ.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρScale : ρ ≤ rScale := hρJ.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hScale : M₀*ρ ≤ s/2 := by
    have H' : ρ * M₀ ≤ s/2 := (le_div_iff₀ hM₀).mp hρScale
    simpa only [mul_comm ρ M₀] using H'
  have hTipCart (tip : Bool) : (E tip).chart.tip = cartPoint a (sideSign tip*b) := by
    rw [hTip tip]
    change endpointPoint a b (sideSign tip) = cartPoint a (sideSign tip*b)
    apply Complex.ext <;> simp [endpointPoint,cartPoint,Complex.mul_re,Complex.mul_im]
  have hCU : (E true).chart.tip.im = b := by
    rw [hTipCart true]; simp [cartPoint,LensHorizontalOverlap.sideSign,Complex.mul_im]
  have hCL : (E false).chart.tip.im = -b := by
    rw [hTipCart false]; simp [cartPoint,LensHorizontalOverlap.sideSign,Complex.mul_im]
  have hTips := d10StoppedW_tipSeparation E hCL hCU
  have hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im := by
    rw [hCL,hZ false]
    exact (d8ActualFixedWindow_axis_anchors_and_middle_band (DC true) (DC false) hCU hCL).1
  have hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im := by
    rw [hCU,hZ true]
    exact (d8ActualFixedWindow_axis_anchors_and_middle_band (DC true) (DC false) hCU hCL).2.1
  choose D0 hD0 using (fun tip : Bool => d10StoppedW_recenter (hTip tip) (D tip))
  have C0 (tip : Bool) : Chart Q (supportTip par (sideSign tip)) (F tip) (F₁ tip) (F₂ tip)
      (D0 tip).Z (D0 tip).Z₁ (sideSign tip) := by
    rw [(hD0 tip).1,(hD0 tip).2,←hTip tip]
    exact DC tip
  have hZ0 (tip : Bool) : (E tip).chart.Z = (D0 tip).Z := (hZ tip).trans (hD0 tip).1.symm
  have hZF : (fun tip => (D0 tip).Z) = Zc := funext (fun tip => (hD0 tip).1)
  have hAxis0 (tip : Bool) (r : ℝ) (hr : r ∈ Icc Q.t₀ Q.t₁) :
      graphPoint χ ((D0 tip).Z (-(r:ℂ))).im = (D0 tip).Z (-(r:ℂ)) := by
    rw [←hZ0 tip]
    exact hAxis tip r hr
  have hCollarStop (tip j : Bool) : ((E tip).collar j).stop = Q.C₁*ρ := by
    have hj := d10StoppedW_endpointBankInvolution tip j
    have hb' := hBank tip (endpointLensUpper tip j)
    simp only [hj] at hb'
    exact hb'.2.2.2.1
  have hBudget := HCirc n (hcN.trans hnN) hn t ht hX
  obtain ⟨hTubeE,hTubeM,hCircleM,hCircle,hRay,hColl,hRadial,hMiddle⟩ :=
    HJ n (hvN.trans hnN) hn t ht hX p a b u h R hDom hSolve hε hda HT HS
      hρ hρb hρη hρMid hScale hρR.le hρS hρ₁ hCutρ.le hSmallK hBudget E F F₁ F₂ D0 C0
      hTip hZ0 hRad hρE hDepth N W stop (fun i j => (hStop i j).le) circle
      (by simpa only [(hD0 true).1] using hBranch)
      (by intro tip r hr; simpa only [(hD0 tip).1] using hAxes tip r hr)
      hAxis0
      (by intro tip right; simpa only [(hD0 tip).1] using hBank tip right)
      (by
        intro right
        simpa only [hZF,gL,gC,gU,lL,rL,lU,rU,yL,yU,w,(hD0 false).1,(hD0 true).1] using hLabels right)
  have hTubeE' (tip j : Bool) (l : ℂ)
      (hl : l ∈ modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j) :
      (D tip).Z l ∈ U := by
    simpa only [(hD0 tip).1] using hTubeE tip j l hl
  unfold D10StoppedBoundaryReceiptsAtPoint
  refine ⟨hBudget,hTubeE',hTubeM,?_⟩
  intro c hInt hMom
  unfold D10StoppedBoundaryAtCoefficient
  exact HW n (hwN.trans hnN) hn t ht hX E F F₁ F₂ Lc N W
    hp c D DC hZ hF hChartA hTipCart hCutSlit hρE hDepth hTips hCL hCU hLower hUpper hAxis
    hCollarStop stop hStop₀ hStop hW hPhase.u_pos hPhase.h_pos hPhase.a_eq hPhase.b_sq hDegree
    hχc hEnds hRight hχ Vm circle hCircleSign hRad rfl Sasm T₀
    HT HS hda hPhase hSolve hInt hMom hDom hXr rfl hM hBranch (hAxes true) (hAxes false)
    hLabels hSeams hHeight hTubeE'
    hTubeM hMatrix hCircleM hCircle hRay hColl hRadial hMiddle hAnch hMiss

/- Backwards-compatible projection. Its type is unchanged. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields
    (Q : Scales) (Xr δ L M dlo dhi rFix Cnum Bnum : ℝ)
    (hFix : 0 < rFix) (hL : 0 ≤ L) (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hU : Q.U = (10/9:ℝ)*dhi) (hV : Q.V = ((8/9:ℝ)*dlo)⁻¹)
    (hME : 2*Q.V*Q.C₁ < M) (hMM : max (Q.c₁/Q.m) 1 < M) :
    let Cbox := (9/4:ℝ)-2*Real.log 2
    let Ebox := mellinEpsilonUpper 1400
    let bmin := endpointBMin Cbox Ebox
    let Kmax := Xr+endpointRMax Cbox
    let Gcap := physicalSzegoValueCap δ Kmax
    let cE := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    let cV := exteriorRayDecayCoeff (endpointUMin Cbox) (2*endpointRMax Cbox)
      bmin (endpointRMax Cbox)/4
    RightAnchor Cbox Ebox Xr →
    ∃ cM > 0, ∃ N₀ : ℕ, 0 < N₀ ∧
    (∀ n : ℕ, N₀ ≤ n → 1/(Real.log (n:ℝ))^2 < rFix) ∧
    let β := min (min cE cM) (cV/2)
    ∀ (n : ℕ), N₀ ≤ n → ∀ (hn : 0 < n) (t : ℝ), 0 ≤ t →
    ∀ (hX : 0 < thetaScale t) (p : ℕ) (hp : 0 < p) (a b u h R : ℝ),
    let lam := (p:ℝ)/(n:ℝ)
    let ε := (mellinW n (thetaScale t) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let ρ := 1/(Real.log (n:ℝ))^2
    let par : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
    let χ := supportCut par Xr
    let ell := upperVerticalGConstant a u h R lam ε
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let Lc := fun tip : Bool => supportChart par (sideSign tip)
    ∀ (E : Bool → CauchyLensEndpointAssemblyData) (F F₁ F₂ : Bool → ℂ → ℂ)
      (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (W : D8StoppedArcRefinement N)
      (c : Fin p → ℂ)
      (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (Lc tip) Q.R Q.S dlo dhi Q.K)
      (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
      (hZ : ∀ tip, (E tip).chart.Z = (D tip).Z)
      (hF : ∀ tip z, F tip z = Lc tip (z-(E tip).chart.tip))
      (hChartA : ∀ tip, AnalyticOnNhd ℂ (Lc tip) (ball (0:ℂ) Q.R))
      (hTip : ∀ tip, (E tip).chart.tip = supportTip par (sideSign tip))
      (hCutSlit : ∀ tip, ∀ z ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
        (D tip).Z z ∉ curvedCut b χ)
      (hρE : ∀ tip, (E tip).ρ = ρ) (hDepth : Q.V*Q.S ≤ b)
      (hAxis : ∀ (tip : Bool) (r : ℝ), r ∈ Icc Q.t₀ Q.t₁ →
        graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im = (E tip).chart.Z (-(r:ℂ)))
      (stop : Bool → Bool → ℝ)
      (hStop₀ : ∀ tip right, 2*(Q.C₁*ρ) ≤ stop tip right)
      (hStop : ∀ tip right, stop tip right < Q.upper)
      (hW : ∀ right tip par', (W right (.inl (tip,par'))).StoppedRadialLiteral (D tip)
        (endpointLensUpper tip right) par' ρ Q.c₁ Q.C₁ (stop tip right))
      (hχc : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
      (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
      (hχ : ∀ y ∈ Ioo (-b) b, DifferentiableAt ℝ χ y)
      (Vm : Option Bool → ℝ) (circle : Bool → ℝ)
      (hCircleSign : ∀ tip, circle tip=1 ∨ circle tip= -1)
      (hRad : ∀ tip, (E tip).o = d8CircleRadial tip)
      (Sasm : Set ℂ) (T₀ : ℝ → ℝ → CauchyPaddedBlocks (D8StoppedArcIndex E N W)),
    let A := d10StoppedSource E N W
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction
    let probe := d10StoppedProbe (E:=E) (N:=N) (R:=W) circle kind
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
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) →
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ) Gcap
      χ (deriv χ) (weightLog d) U (physicalWeightLogDomain d) (physicalSzegoGuard a)) →
    128 ≤ d*a →
    (2/R = 1+ε*(Real.log u+1-Cbox)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight n t d)) →
    (let γ := physicalMomentPoint a b χ
     let f := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight n d ε)
     ∀ j < p, Integrable (fun y => (γ y)^j*f y) ∧ (∫ y, (γ y)^j*f y)=0) →
    (hDom : par ∈ saddleParamDomain Cbox Ebox) →
    (∀ l ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ ((D true).Z l) = -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ (tip : Bool) (r : ℝ), r ∈ Icc 0 Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ) →
    (∀ tip right : Bool,
      let j := endpointLensUpper tip right
      let B := (E tip).collar j
      0 < B.start ∧ B.start < Q.C₁*ρ ∧ B.start ≤ Q.S ∧ B.stop = Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay j B.start)-supportTip par (sideSign tip)‖ = ρ ∧
      B.point '' Icc 0 B.len =
        (fun r => (D tip).Z (lensRay j r)) '' Icc B.start (Q.C₁*ρ) ∧
      (∀ r ∈ Icc 0 Q.S, r < B.start →
        ‖(D tip).Z (lensRay j r)-supportTip par (sideSign tip)‖ < ρ) ∧
      (∀ r ∈ Icc 0 Q.S, B.start < r →
        ρ < ‖(D tip).Z (lensRay j r)-supportTip par (sideSign tip)‖) ∧
      (∀ l ∈ modelSupport ρ Q.c₁ Q.C₁ B.start Q.upper j,
        (D tip).Z l ∉ curvedCut b χ ∧
        cE*ρ^(3/2:ℝ) ≤ (physicalSupportPhase par Xr ((D tip).Z l)).re ∧
        ∀ z : ℝ, 0 ≤ z →
          ‖Complex.exp ((-(z:ℝ):ℂ)*physicalSupportPhase par Xr ((D tip).Z l))‖ ≤
            Real.exp (-(z*cE*ρ^(3/2:ℝ))))) →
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
    D8StoppedArcMatrixCertificate E N W circle kind ((Cnum^2*Bnum)*(ρ^2)⁻¹) T₀ →
    (∀ i j, i≠j → ∀ᵐ s ∂volume.restrict (A i).support, (A i).point s∉(A j).closedSource) →
    (∀ i, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ r in 𝓝[>] (0:ℝ), probe τ r i s∉Sasm) →
    D10StoppedBoundaryAtCoefficient Q n p a b u h R lam d ε ρ β χ ell E F N W circle Sasm T₀ c := by
  intro Cbox Ebox bmin Kmax Gcap cE cV hXr
  obtain ⟨cM,hcM,N₀,hN₀,hRadius,HW⟩ := exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields_and_receipts
    Q Xr δ L M dlo dhi rFix Cnum Bnum hFix hL hdlo hdhi hSmall hLarge hU hV hME hMM hXr
  refine ⟨cM,hcM,N₀,hN₀,hRadius,?_⟩
  intro β n hnN hn t ht hX p hp a b u h R lam ε d ρ par χ ell U φ Lc
    E F F₁ F₂ N W c D DC hZ hF hChartA hTip hCutSlit hρE hDepth hAxis
    stop hStop₀ hStop hW hχc hEnds hRight hχ Vm circle hCircleSign hRad Sasm T₀
    A kind probe w yL yU lL rL lU rU gL gU gC g lo hi Zc
    HT HS hda hSolve hInt hMom hDom hBranch hAxes hBank hLabels hSeams hHeight hMatrix hAnch hMiss
  have hAt := HW n hnN hn t ht hX p hp a b u h R E F F₁ F₂ N W D DC hZ hF hChartA hTip hCutSlit
    hρE hDepth hAxis stop hStop₀ hStop hW hχc hEnds hRight hχ Vm circle hCircleSign hRad
    Sasm T₀ HT HS hda hSolve hDom hBranch hAxes hBank hLabels hSeams hHeight hMatrix hAnch hMiss
  unfold D10StoppedBoundaryReceiptsAtPoint at hAt
  exact hAt.2.2.2 c hInt hMom

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields_and_receipts
#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields
