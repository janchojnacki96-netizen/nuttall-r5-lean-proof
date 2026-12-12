import Nuttall.DeficitID10ActualNativeEndpointJumpRetainedFrame
import Nuttall.DeficitID10ActualNativeMiddleJumpFields
import Nuttall.DeficitID10ActualNativeCircleJumpFields
import Nuttall.DeficitIMellinActualUniformVerticalDelta

/-! Prepare the exact eight geometric and measured jump fields of
the first-order stopped W on the same chosen frame and native
refinement. The constants are chosen before rank and before any
homogeneous row. This does not construct the boundary operator. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set MeasureTheory Metric TruncatedDeformation
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles LensGlobalBlend
open LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open CurvedRoot LowerEndpointGraph EndpointPositivity RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open PhysicalPhaseAdapter PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open OuterLog OuterPhysicalPrefactor PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Matrix.Norms.Operator

set_option autoImplicit false

private theorem d10JumpPack_recenter {A B : ℂ} {F : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (h : A = B) (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate B F r s dlo dhi K,
      D'.Z = D.Z ∧ D'.Z₁ = D.Z₁ := by
  subst B
  exact ⟨D,rfl,rfl⟩

/-- The exact pointwise tube and jump receipts, with one explicit
family of inverse coordinate maps. This aliases the eight original
predicates without choosing or transporting a native contour. -/
def D10StoppedJumpFieldsAtPoint
    (Q : Scales) (n : ℕ) (a b u h R lam d ε ρ M cE cM cV BM BV Ac : ℝ)
    (χ : ℝ → ℝ) (E : Bool → CauchyLensEndpointAssemblyData)
    (F : Bool → ℂ → ℂ) (N : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (Rr : D8StoppedArcRefinement N) (Z : Bool → ℂ → ℂ) (φ : ℂ → ℂ)
    (circle : Bool → ℝ) : Prop :=
    let T := physicalCutTube (curvedCut b χ) (M*ρ)
    let P (tip j : Bool) := modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E N Rr)
    let Δ := d8ActualMellinLipDelta n a b u h R lam d ε χ
    let cell := fun (c : ℝ) (S : CauchyAnalyticSource) =>
      AEStronglyMeasurable (fun t => Δ (S.point t)) (volume.restrict S.support) ∧
      ∀ᵐ t ∂volume.restrict S.support, S.point t ∈ T \ curvedCut b χ ∧
        ‖Δ (S.point t)‖ ≤ (BM / Real.sqrt ρ) * Real.exp (-((n:ℝ)*c*ρ^(3/2:ℝ)))
    (∀ tip j, ∀ l ∈ P tip j, Z tip l ∈ T) ∧
    (∀ right, ∀ z ∈ graphPoint (d8ActualStoppedLensMiddleAbscissa E Q ρ χ right) ''
      Icc (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true), z ∈ T \ curvedCut b χ) ∧
    (∀ (tip : Bool) (j : Fin 24),
      AEStronglyMeasurable (fun t : ℝ =>
        actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip) (decide (circle tip=1))
          (((E tip).analyticSource (.inl j)).point t))
        (volume.restrict ((E tip).analyticSource (.inl j)).support)) ∧
    (∀ (tip : Bool) (j : Fin 24), ∀ᵐ t ∂volume.restrict ((E tip).support (.inl j)),
      ‖actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip) (decide (circle tip=1))
        ((E tip).point (.inl j) t)‖ ≤ Ac/((n:ℝ)*ρ^2)) ∧
    (∀ tip : Bool, ∀ s ∈ Ioi ρ,
      let σ := physicalMellinBankSign tip
      ‖physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d))
          a b u h R lam ε σ d (n:ℝ) s‖ ≤
        (BV / Real.sqrt ρ) * Real.exp (-((n:ℝ)*(cV*ε)*ρ^(3/2:ℝ)))) ∧
    (∀ tip j : Bool, cell cE ((E tip).analyticSource (.inr (some j)))) ∧
    (∀ (bank tip par : Bool)
        (k : Fin (d8StoppedArcParents E N Rr (.inr (bank,.inl (tip,par)))).count),
      cell cE (A ⟨.inr (bank,.inl (tip,par)),k⟩)) ∧
    (∀ (bank : Bool) (j : Option Bool)
        (k : Fin (d8StoppedArcParents E N Rr (.inr (bank,.inr j))).count),
      cell cM (A ⟨.inr (bank,.inr j),k⟩))

private theorem d10JumpPack_raySign (tip : Bool) :
    physicalMellinBankSign tip = 1 ∨ physicalMellinBankSign tip = -1 := by
  cases tip <;> simp [physicalMellinBankSign]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem exists_actual_firstOrder_stopped_jump_fields
    (Q : Scales) (Xr δ L M dlo dhi : ℝ) (hL : 0 ≤ L)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hLarge : 2*dhi ≤ Q.C₁)
    (hU : Q.U = (10/9:ℝ)*dhi) (hV : Q.V = ((8/9:ℝ)*dlo)⁻¹)
    (hME : 2*Q.V*Q.C₁ < M) (hMM : max (Q.c₁/Q.m) 1 < M) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E₀ := mellinEpsilonUpper 1400
    let B₀ := endpointRMax C
    let Kmax := Xr+B₀
    let Gcap := physicalSzegoValueCap δ Kmax
    let cE := endpointSupportDecayConstant Q.V Q.c₁ Q.C₁
    let BM := physicalLensJumpPrefactor δ Kmax L 1
    let cV := exteriorRayDecayCoeff (endpointUMin C) (2*B₀) (endpointBMin C E₀) B₀/4
    let BV := verticalOuterUniformConstant (szegoInfinityExponentCap Gcap L) B₀ B₀ B₀
    let Ac := d8ActualNativeCircleJumpCap Q C δ Kmax L
    let K := 2*Real.exp (szegoInfinityExponentCap Gcap L)*
      Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*B₀))
    let κ := exteriorRayDecayCoeff (endpointUMin C) (2*B₀) (endpointBMin C E₀) B₀/(Q.U*Q.V)^(3/2:ℝ)
    RightAnchor C E₀ Xr →
    0 < cE ∧ 0 ≤ BM ∧ 0 < cV ∧ 0 ≤ BV ∧ 0 ≤ Ac ∧
    ∃ η > 0, ∃ s > 0, ∃ cM > 0, ∃ Nv : ℕ, 0 < Nv ∧
    ∀ (n : ℕ), Nv ≤ n → ∀ (hn : 0 < n) (t : ℝ), 0 ≤ t →
    ∀ (htX : 0 < thetaScale t) (m : ℕ) (a b u h R : ℝ),
    let lam := (m:ℝ)/(n:ℝ)
    let ε := (mellinW n (thetaScale t) hn htX)⁻¹
    let d := 4*(n:ℝ)*ε
    let ρ := 1/(Real.log (n:ℝ))^2
    let p : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
    let χ := supportCut p Xr
    let T := physicalCutTube (curvedCut b χ) (M*ρ)
    let φ := fun z : ℂ => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    (hp : p ∈ saddleParamDomain C E₀) →
    (hSolve : 2/R = 1+ε*(Real.log u+1-C)) →
    (hε : 0 < ε) → (hda : 128 ≤ d*a) →
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) →
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ) Gcap
      χ (deriv χ) (weightLog d) T (physicalWeightLogDomain d) (physicalSzegoGuard a)) →
    (hρ : ρ ∈ Ioc 0 Q.ρmax) → (hρb : ρ ≤ b) → (hρη : ρ ≤ η) →
    (hρB : ρ ≤ d8MiddleNormalizedHeightMargin C Q*endpointBMin C E₀) →
    (hScale : max (Q.c₁/Q.m) 1*ρ ≤ s/2) →
    (hρR : 2*ρ ≤ Q.R) → (hρS : Q.U*(2*ρ) ≤ Q.S) →
    (hρ₁ : 2*ρ ≤ 1) → (hCutρ : Q.C₁*ρ ≤ Q.S) → (hSmallK : Q.K*(2*ρ) ≤ Q.V⁻¹/8) →
    D7CircleBudget (n:ℝ) ρ κ ε Q.V⁻¹ K (Real.exp (Gcap/2)) (Real.exp Gcap) →
    ∀ (E : Bool → CauchyLensEndpointAssemblyData) (F F₁ F₂ : Bool → ℂ → ℂ)
      (D : ∀ tip : Bool, PhysicalEndpointInverseCertificate
        (supportTip p (sideSign tip)) (supportChart p (sideSign tip)) Q.R Q.S dlo dhi Q.K)
      (DC : ∀ tip : Bool, Chart Q (supportTip p (sideSign tip)) (F tip) (F₁ tip) (F₂ tip)
        (D tip).Z (D tip).Z₁ (sideSign tip))
      (hTip : ∀ tip, (E tip).chart.tip = supportTip p (sideSign tip))
      (hZ : ∀ tip, (E tip).chart.Z = (D tip).Z)
      (hFrameAxis : ∀ tip, (E tip).o = d8CircleRadial tip)
      (hFrameRadius : ∀ tip, (E tip).ρ = ρ)
      (hDepth : Q.V*Q.S ≤ b)
      (N : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Rr : D8StoppedArcRefinement N)
      (stop : Bool → Bool → ℝ) (hStop : ∀ tip right, stop tip right ≤ Q.upper)
      (circle : Bool → ℝ),
    let P (tip j : Bool) := modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j
    let w := d8AxisFixedWidth Q
    let yL := ((D false).Z (-(Q.t₀:ℂ))).im
    let yU := ((d8ConjugateChartFn (D true).Z) (-(Q.t₀:ℂ))).im
    let lL := yL+w
    let rL := yL+4*w
    let lU := yU+w
    let rU := yU+4*w
    let gL := fun right => joinedPhysical lL rL (yL+2*w) w ρ right χ
      (d8ActualOldHorizontalBank Q (D false).Z false right ρ)
    let gC := fun right y => χ y+sideSign right*ρ
    let gU := fun right y => joinedPhysical lU rU (yU+2*w) w ρ right (fun t => χ (-t))
      (fun t => d8ActualOldHorizontalBank Q (D true).Z true right ρ (-t)) (-y)
    (∀ l ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane, φ ((D true).Z l) = -(4/3:ℂ)*l^(3/2:ℂ)) →
    (∀ (tip : Bool) (r : ℝ), r ∈ Icc 0 Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ) →
    (∀ (tip : Bool) (r : ℝ), r ∈ Icc Q.t₀ Q.t₁ →
      graphPoint χ ((D tip).Z (-(r:ℂ))).im = (D tip).Z (-(r:ℂ))) →
    (∀ tip right : Bool,
      let j := endpointLensUpper tip right
      let B := (E tip).collar j
      0 < B.start ∧ B.start < Q.C₁*ρ ∧ B.start ≤ Q.S ∧ B.stop = Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay j B.start)-supportTip p (sideSign tip)‖ = ρ ∧
      B.point '' Icc 0 B.len =
        (fun r => (D tip).Z (lensRay j r)) '' Icc B.start (Q.C₁*ρ) ∧
      (∀ r ∈ Icc 0 Q.S, r < B.start →
        ‖(D tip).Z (lensRay j r)-supportTip p (sideSign tip)‖ < ρ) ∧
      (∀ r ∈ Icc 0 Q.S, B.start < r →
        ρ < ‖(D tip).Z (lensRay j r)-supportTip p (sideSign tip)‖) ∧
      (∀ l ∈ P tip j, (D tip).Z l ∉ curvedCut b χ ∧
        cE*ρ^(3/2:ℝ) ≤ (physicalSupportPhase p Xr ((D tip).Z l)).re ∧
        ∀ z : ℝ, 0 ≤ z →
          ‖Complex.exp ((-(z:ℝ):ℂ)*physicalSupportPhase p Xr ((D tip).Z l))‖ ≤
            Real.exp (-(z*cE*ρ^(3/2:ℝ))))) →
    (∀ right, D8StoppedLipLabelCarriers (N right) (D false).Z (D true).Z ρ Q.c₁ Q.C₁
      (stop false right) (stop true right) (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (gC right) (gU right) lL rL (-rU) (-lU)) →
    D10StoppedJumpFieldsAtPoint Q n a b u h R lam d ε ρ M cE cM cV BM BV Ac
      χ E F N Rr (fun tip => (D tip).Z) φ circle := by
  intro C E₀ B₀ Kmax Gcap cE BM cV BV Ac K κ hXr
  have hE₀ : 0 ≤ E₀ := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨η,hη,HC⟩ := exists_actual_d7_native_circle_jump_fields C E₀ hE₀
  obtain ⟨s,hs,cM,hcM,HM⟩ := exists_actual_native_middle_jump_fields Q hE₀ hXr
  obtain ⟨hcV,hBV,Nv,hNv,HV⟩ := exists_actual_anchor_vertical_delta_uniform (Xr:=Xr) (δ:=δ) hL
  have hcE : 0 < cE := endpointSupportDecayConstant_pos Q.V_pos Q.c₁_pos
    (by linarith only [hLarge,hdhi])
  have hM : 1 < M := (le_max_right (Q.c₁/Q.m) 1).trans_lt hMM
  refine ⟨hcE,physicalLensJumpPrefactor_nonneg δ Kmax L 1,hcV,hBV,
    d8ActualNativeCircleJumpCap_nonneg Q C δ Kmax L,η,hη,s,hs,cM,hcM,Nv,hNv,?_⟩
  intro n hnV hn t ht htX m a b u h R lam ε d ρ p χ T φ
    hp hSolve hε hda HT HS hρ hρb hρη hρB hScale hρR hρS hρ₁ hCutρ hSmallK hBudget
    E F F₁ F₂ D DC hTip hZ hFrameAxis hFrameRadius hDepth N Rr stop hStop circle
    P w yL yU lL rL lU rU gL gC gU hBranch hAxes hAxisGraph hBank hLabels
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hnR) hε
  have hDegree : (n:ℝ)*(p 5) = (m:ℝ) := by
    change (n:ℝ)*((m:ℝ)/(n:ℝ)) = (m:ℝ)
    field_simp [hnR.ne']
  have hAU : supportTip p (sideSign true) = exteriorPhaseRayPoint a b 1 0 := by
    change endpointPoint a b (sideSign true) = exteriorPhaseRayPoint a b 1 0
    apply Complex.ext <;> simp [endpointPoint,exteriorPhaseRayPoint,LensHorizontalOverlap.sideSign,
      Complex.mul_re,Complex.mul_im]
  obtain ⟨Dplus,hDplusZ,hDplusW⟩ := d10JumpPack_recenter hAU (D true)
  have Cplus : Chart Q (exteriorPhaseRayPoint a b 1 0) (F true) (F₁ true) (F₂ true)
      Dplus.Z Dplus.Z₁ 1 := by
    rw [hDplusZ,hDplusW,←hAU]
    exact DC true
  have hFrameTip (tip : Bool) : (E tip).chart.tip = d8CircleCenter a b tip := by
    rw [hTip tip]
    change endpointPoint a b (sideSign tip) = d8CircleCenter a b tip
    cases tip <;> apply Complex.ext <;>
      simp [endpointPoint,d8CircleCenter,cauchyD8CircleCenter,LensHorizontalOverlap.sideSign,
        Complex.mul_re,Complex.mul_im]
  have hA : (E true).chart.tip.im = b := by
    rw [hFrameTip true]
    simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  have hB : (E false).chart.tip.im = -b := by
    rw [hFrameTip false]
    simp [d8CircleCenter,cauchyD8CircleCenter,Complex.mul_im]
  have CU : Chart Q (E true).chart.tip (F true) (F₁ true) (F₂ true) (D true).Z (D true).Z₁ 1 := by
    rw [hTip true]; exact DC true
  have CL : Chart Q (E false).chart.tip (F false) (F₁ false) (F₂ false) (D false).Z (D false).Z₁ (-1) := by
    rw [hTip false]; exact DC false
  obtain ⟨hTC,hColl,hRadial⟩ :=
    d8ActualNativeEndpointDelta_fields_of_retained_frame Q n m E D Rr stop hLabels hStop
      hE₀ hp hρ hρb hd hDegree hdlo hdhi hSmall hLarge hV hDepth hME hL hAxes hBank HT HS
  obtain ⟨hTM,hMiddle⟩ := HM (p:=p) hp n m hDegree hρ (by linarith only [hρ₁]) hd hL hρB hMM hScale E
    (fun tip => (D tip).Z) (fun tip => (D tip).Z₁) F F₁ F₂ CU CL hZ hA hB hDepth Rr stop
    (hAxisGraph false) (hAxisGraph true) hLabels HT HS
  have hBr : ∀ l ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      φ (Dplus.Z l) = -(4/3:ℂ)*l^(3/2:ℂ) := by
    simpa only [hDplusZ] using hBranch
  have hAx : ∀ r ∈ Icc 0 Q.S, Dplus.Z (-(r:ℂ)) ∈ curvedCut b χ := by
    simpa only [hDplusZ] using hAxes true
  obtain ⟨hCircleM,hCircle⟩ := HC Q n hn hXr hp rfl hd hda Dplus Cplus HT HS
    hL hρ.1 hρb hρR hρS hU hρ₁ hε hM hdhi hLarge hCutρ hSmallK hρη E circle
    hFrameTip hFrameAxis hFrameRadius hBudget hBr hAx
  unfold D10StoppedJumpFieldsAtPoint
  refine ⟨hTC,hTM,hCircleM,hCircle,?_,hColl,hRadial,hMiddle⟩
  intro tip r hr
  exact HV n hnV hn t ht htX m a b u h R M hp hSolve HT HS
    (physicalMellinBankSign tip) (d10JumpPack_raySign tip) r hr

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_firstOrder_stopped_jump_fields
