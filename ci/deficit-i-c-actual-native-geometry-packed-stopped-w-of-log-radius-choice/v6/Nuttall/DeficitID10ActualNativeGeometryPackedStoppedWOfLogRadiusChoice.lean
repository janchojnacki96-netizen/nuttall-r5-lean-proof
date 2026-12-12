import Nuttall.DeficitID10ActualNativeGeometryPackedStoppedW
import Nuttall.DeficitID10ActualStoppedJumpFieldsOfLogRadiusChoice
import Nuttall.DeficitID10ActualStoppedBoundaryOfSameNativeCircleDataOfLogRadiusChoice
import Nuttall.DeficitIAiryActualCircleBudgetOfLogRadiusChoice
import Nuttall.DeficitID9ActualTwoRadiusBudget

/-! One fixed packet of scales and rank cutoffs for the rich native
W data of the same realized J. The radius is the one supplied by J,
and either manuscript choice is admitted. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric TruncatedDeformation HomogeneousRow
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open LensGlobalBlend LensActualEndpointSupport LensEndpointActualLift LensEndpointPhysicalSupport
open CurvedRoot LowerEndpointGraph RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open EndpointPositivity PhysicalPhaseAdapter PhysicalVerticalOuterBound PhysicalVerticalJumpBound
open OuterLog OuterReflection OuterPhysicalPrefactor PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

set_option autoImplicit false

private theorem d10LiteralRadius_recenter {A B : ℂ} {F : ℂ→ℂ} {r s dlo dhi K : ℝ}
    (h : A = B) (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate B F r s dlo dhi K,
      D'.Z = D.Z ∧ D'.Z₁ = D.Z₁ := by
  subst B
  exact ⟨D,rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem exists_actual_stopped_w_on_same_native_geometry_of_log_radius_choice
    {Xr rExtra R₀ δ L : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (hL : 0 ≤ L) (hXr : RightAnchor D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr) :
    let B := d10StoppedWScales_of_actual_outerScales S UC δ L hL
    let Q := S.Q
    let Cbox := D10StoppedWScales.Cbox
    let Ebox := D10StoppedWScales.Ebox
    ∃ cM > 0, ∃ rAfter > 0, ∃ N₀ : ℕ, 0 < N₀ ∧
    ∀ {n p : ℕ} {t : ℝ}, N₀ ≤ n →
      ∀ (P : D10StoppedWPoint n p t) (ρ : ℝ),
      (ρ = 1/(Real.log (n:ℝ))^2 ∨ ρ = 1/(Real.log (n:ℝ))^3) →
      1 < n →
      ρ < rAfter →
      ρ ∈ Ioc 0 Q.ρmax →
      2*ρ < Q.R →
      Q.U*(2*ρ) ≤ Q.S →
      Q.K*(2*ρ) ≤ Q.V⁻¹/8 →
      2*ρ ≤ 1 →
      ρ < d8AxisFixedWidth Q →
      Q.C₁*ρ < Q.S →
      Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀ →
      Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q →
      Q.c₁*ρ ≤ (Q.t₁-Q.t₀)/2 →
      P.par ∈ saddleParamDomain Cbox Ebox →
      2/P.R = 1+P.ε*(Real.log P.u+1-Cbox) →
      128 ≤ P.d*P.a →
      PhysicalCutTubeClearance P.a B.δ B.Kmax P.d ρ B.M 128 (curvedCut P.b (P.cut B)) →
      SzegoLocalTubeData P.a P.b B.Xr B.L (B.δ/2) (physicalSzegoDerivativeCap B.δ)
        B.Gcap (P.cut B) (deriv (P.cut B)) (weightLog P.d)
        (physicalCutTube (curvedCut P.b (P.cut B)) (B.M*ρ))
        (physicalWeightLogDomain P.d) (physicalSzegoGuard P.a) →
      ∀ {circle : Bool→ℝ}, (∀ tip, circle tip=1 ∨ circle tip= -1) →
      ∀ (J : D10ActualNativeGeometry Q S.dlo S.dhi Xr ρ R₀ UC.speedCap UC.countCap P.par circle),
      D10StoppedBoundaryReceiptsAtPoint Q n p t P.a P.b P.u P.h P.R P.lam P.d P.ε ρ
        (B.slack cM) (P.cut B) P.level Cbox Ebox B.δ B.Kmax B.L B.M
        J.contour.E J.contour.F J.N J.R (fun tip => (J.frame tip).D.Z) circle J.contour.Sasm
        (Classical.choose J.matrix) := by
  intro B Q Cbox Ebox
  let bmin := D10StoppedWScales.bmin
  let Kmax := B.Kmax
  let Gcap := B.Gcap
  let cE := B.cE
  let cV := D10StoppedWScales.cV
  let BM := physicalLensJumpPrefactor δ Kmax L 1
  let BV := verticalOuterUniformConstant (szegoInfinityExponentCap Gcap L)
    (endpointRMax Cbox) (endpointRMax Cbox) (endpointRMax Cbox)
  let Ac := d8ActualNativeCircleJumpCap Q Cbox δ Kmax L
  have hEbox : 0 ≤ Ebox := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨hcE,hBM,hcV,hBV,hAc,ηJ,hηJ,s,hs,cM,hcM,Nv,hNv,HJ⟩ :=
    exists_actual_stopped_jump_fields_of_log_radius_choice Q Xr δ L B.M S.dlo S.dhi hL
      S.dlo_pos S.dhi_pos S.C_small S.C_large S.U_eq S.V_eq B.hME B.hMM hXr
  obtain ⟨ηC,hηC,HW⟩ :=
    exists_d10_actual_stopped_boundary_of_same_native_circle_data_of_log_radius_choice Cbox Ebox hEbox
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
  obtain ⟨Nc,hNc,HCirc⟩ := exists_actual_d7_circle_budget_of_log_radius_choice
    (c:=Q.V⁻¹) hκc (inv_pos.mpr Q.V_pos) hKc (Real.exp_pos (Gcap/2)).le (Real.exp_pos Gcap).le
  obtain ⟨hβ,Nw,hNw,HNum⟩ := exists_actual_d9_scalar_budget_of_log_radius_choice
    (cL:=min cE cM) (cV:=cV) (Ap:=Ac) (Am:=Ac) (BL:=BM) (BV:=BV) (C₀:=B.Cnum) (B₀:=B.Bnum)
    (lt_min hcE hcM) hcV hAc hBM hBV
  obtain ⟨sχ,hsχ,Hχ⟩ := exists_same_anchor_closedZero_preparation hEbox hXr
  let M₀ := max (Q.c₁/Q.m) 1
  have hM₀ : 0 < M₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hM : 1 < B.M := (le_max_right (Q.c₁/Q.m) 1).trans_lt B.hMM
  let rMid := d8MiddleNormalizedHeightMargin Cbox Q*bmin
  let rScale := (s/2)/M₀
  let rJ := min ηJ (min bmin (min rMid rScale))
  let rAfter := min S.rFix (min ηC rJ)
  have hrJ : 0 < rJ := lt_min hηJ (lt_min hbmin
    (lt_min (mul_pos (d8MiddleNormalizedHeightMargin_pos Cbox Q) hbmin)
      (div_pos (half_pos hs) hM₀)))
  have hrAfter : 0 < rAfter := lt_min S.rFix_pos (lt_min hηC hrJ)
  let N₀ := max Nw (max Nv Nc)
  have hwN : Nw ≤ N₀ := le_max_left _ _
  have hvN : Nv ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hcN : Nc ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨cM,hcM,rAfter,hrAfter,N₀,hNw.trans_le hwN,?_⟩
  intro n p t hnN P ρ hRadius hn₁ hρAfter hρ hρR hρS hSmallK hρ₁ hWidth hCutρ hClear hPad
    hWidthPar hDom hSolve hda HT HS circle hCircleSign J
  let a := P.a
  let b := P.b
  let u := P.u
  let h := P.h
  let R := P.R
  let lam := P.lam
  let ε := P.ε
  let d := P.d
  let par := P.par
  let χ := P.cut B
  let φ := P.phase B
  let ell := P.level
  let Lc := P.Lc
  let U := physicalCutTube (curvedCut b χ) (B.M*ρ)
  let E := J.contour.E
  let F := J.contour.F
  let F₁ := fun tip => d10FrameDeriv par tip (E tip).chart.tip
  let F₂ := fun tip => d10FrameSecond par tip (E tip).chart.tip
  let N := J.N
  let W := J.R
  let D := fun tip => (J.frame tip).D
  let stop (tip right : Bool) : ℝ := if tip then J.stopU right else J.stopL right
  let Vm := d10NativeMiddleSpeed Q R₀ UC.speedCap
  let Sasm := J.contour.Sasm
  let T₀ := Classical.choose J.matrix
  let hn := P.hn
  let hp := P.hp
  let ht := P.ht
  let hX := P.hX
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hε : 0 < ε := inv_pos.mpr (mellinW_spec hn hX).1
  have hDegree : (n:ℝ)*lam = (p:ℝ) := by dsimp only [lam,D10StoppedWPoint.lam]; field_simp [hnR.ne']
  have hPhase : PhaseData a b u h R lam ε := (saddleParamDomain_inputs hEbox hDom).1
  have hb : bmin ≤ b := by
    have H' := hDom.1.1 (1 : Fin 7)
    simpa [bmin,parameterLower,par] using H'
  have hρFix : ρ ∈ Ioc 0 S.rFix := ⟨hρ.1,(hρAfter.trans_le (min_le_left _ _)).le⟩
  have hρC : ρ ≤ ηC := hρAfter.le.trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρJ : ρ < rJ := hρAfter.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρη : ρ ≤ ηJ := hρJ.le.trans (min_le_left _ _)
  have hρb : ρ < b := hρJ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans hb))
  have hρMid : ρ ≤ rMid := hρJ.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρScale : ρ ≤ rScale := hρJ.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hScale : M₀*ρ ≤ s/2 := by
    have H' : ρ * M₀ ≤ s/2 := (le_div_iff₀ hM₀).mp hρScale
    simpa only [mul_comm ρ M₀] using H'
  have hρR' : ρ < Q.R := by linarith only [hρ.1,hρR]
  have hUC : Q.U<Q.C₁ := by rw [S.U_eq]; linarith only [S.C_large,S.dhi_pos]
  have DC (tip : Bool) : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip) := (J.frame tip).C
  have hTip (tip : Bool) : (E tip).chart.tip = supportTip par (sideSign tip) := by
    change (J.frame tip).E.chart.tip = supportTip P.par (sideSign tip)
    rw [(J.frame tip).center]
    cases tip <;> simp [supportTip,endpointPoint,d8CircleCenter,cauchyD8CircleCenter,sideSign]
  have hZ (tip : Bool) : (E tip).chart.Z = (D tip).Z := (J.frame tip).Z_eq
  have hF (tip : Bool) (z : ℂ) : F tip z = Lc tip (z-(E tip).chart.tip) := rfl
  have hρE (tip : Bool) : (E tip).ρ = ρ := (J.frame tip).radius
  have hDepth : Q.V*Q.S ≤ b := S.depth_lo.trans (S.depth_box.trans hb)
  have hAxis (tip : Bool) (r : ℝ) (hr : r ∈ Icc Q.t₀ Q.t₁) :
      graphPoint χ ((E tip).chart.Z (-(r:ℂ))).im = (E tip).chart.Z (-(r:ℂ)) := by
    rw [hZ tip]
    exact (J.frame tip).axisGraph r hr
  have hBranch : ∀ l ∈ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane,
      φ ((D true).Z l) = -(4/3:ℂ)*l^(3/2:ℂ) := (J.frame true).slitPhase
  have hAxes (tip : Bool) (r : ℝ) (hr : r ∈ Icc 0 Q.S) :
      (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ := (J.frame tip).axisCut r hr
  have hRad (tip : Bool) : (E tip).o = d8CircleRadial tip := by
    change (J.frame tip).E.o = d8CircleRadial tip
    cases tip
    · simpa [d8CircleRadial] using (J.frame false).orientation
    · simpa [d8CircleRadial] using (J.frame true).orientation
  have hStop₀ (tip right : Bool) : 2*(Q.C₁*ρ) ≤ stop tip right := by
    cases tip
    · exact (J.stopLower right).1
    · exact (J.stopLower right).2
  have hStop (tip right : Bool) : stop tip right < Q.upper := by
    cases tip
    · exact (J.stops right).1.2
    · exact (J.stops right).2.2
  have hW (right tip j : Bool) : (W right (.inl (tip,j))).StoppedRadialLiteral (D tip)
      (endpointLensUpper tip right) j ρ Q.c₁ Q.C₁ (stop tip right) := by
    cases tip
    · exact (J.radial right j).1
    · exact (J.radial right j).2
  have hTipCart (tip : Bool) : (E tip).chart.tip = cartPoint a (sideSign tip*b) := by
    rw [hTip tip]
    change endpointPoint a b (sideSign tip) = cartPoint a (sideSign tip*b)
    apply Complex.ext <;> simp [endpointPoint,cartPoint,Complex.mul_re,Complex.mul_im]
  have hCU : (E true).chart.tip.im = b := by
    rw [hTipCart true]; simp [cartPoint,LensHorizontalOverlap.sideSign,Complex.mul_im]
  have hCL : (E false).chart.tip.im = -b := by
    rw [hTipCart false]; simp [cartPoint,LensHorizontalOverlap.sideSign,Complex.mul_im]
  have hTips (tip : Bool) : 2*b ≤ ‖(E tip).chart.tip-(E (!tip)).chart.tip‖ := by
    have H' := Complex.abs_im_le_norm ((E tip).chart.tip-(E (!tip)).chart.tip)
    cases tip
    · simp only [Bool.not_false,Complex.sub_im,hCL,hCU] at H'
      exact (by linarith only [neg_le_abs (-(b)-b)] : 2*b ≤ |-(b)-b|).trans H'
    · simp only [Bool.not_true,Complex.sub_im,hCU,hCL] at H'
      exact (by linarith only [le_abs_self (b-(-b))] : 2*b ≤ |b-(-b)|).trans H'
  have hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im := by
    rw [hCL,hZ false]
    exact (d8ActualFixedWindow_axis_anchors_and_middle_band (DC true) (DC false) hCU hCL).1
  have hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im := by
    rw [hCU,hZ true]
    exact (d8ActualFixedWindow_axis_anchors_and_middle_band (DC true) (DC false) hCU hCL).2.1
  have hCollarStop (tip j : Bool) : ((E tip).collar j).stop = Q.C₁*ρ :=
    (J.frame tip).collarStop j
  choose D0 hD0 using (fun tip : Bool => d10LiteralRadius_recenter (hTip tip) (D tip))
  have C0 (tip : Bool) : Chart Q (supportTip par (sideSign tip)) (F tip) (F₁ tip) (F₂ tip)
      (D0 tip).Z (D0 tip).Z₁ (sideSign tip) := by
    rw [(hD0 tip).1,(hD0 tip).2,←hTip tip]
    exact DC tip
  have hZ0 (tip : Bool) : (E tip).chart.Z = (D0 tip).Z := (hZ tip).trans (hD0 tip).1.symm
  have hAxis0 (tip : Bool) (r : ℝ) (hr : r ∈ Icc Q.t₀ Q.t₁) :
      graphPoint χ ((D0 tip).Z (-(r:ℂ))).im = (D0 tip).Z (-(r:ℂ)) := by
    rw [←hZ0 tip]
    exact hAxis tip r hr
  have hPar : (![a,b,u,h,R,(p:ℝ)/(n:ℝ),(mellinW n (thetaScale t) hn hX)⁻¹] :
      PhaseParameterVector) = P.par := rfl
  have hCutDef : supportCut P.par Xr = χ := rfl
  have hPhaseDef (z : ℂ) : phaseWithRoot a u h R ((p:ℝ)/(n:ℝ))
      (mellinW n (thetaScale t) hn hX)⁻¹ z (curvedRoot a b χ z) = φ z := rfl
  have hTubeDef : physicalCutTube (curvedCut b χ) (B.M*ρ) = U := rfl
  have hbDef : P.par 1 = b := rfl
  have hEE (tip : Bool) : E tip = (J.frame tip).E := rfl
  have hTipFrame (tip : Bool) :
      (J.frame tip).E.chart.tip = supportTip P.par (sideSign tip) := hTip tip
  have hBudget := HCirc n (hcN.trans hnN) hn t ht hX ρ hRadius
  obtain ⟨hLog,hDampL,hDampV,hThreshold,hBig,_⟩ := HNum n (hwN.trans hnN) hn t ht hX
  obtain ⟨hTubeE,hTubeM,hCircleM,hCircle,hRay,hColl,hRadial,hMiddle⟩ :=
    HJ n (hvN.trans hnN) hn t ht hX p a b u h R ρ hRadius hDom hε hda HT HS
      hρ hρb.le hρη hρMid hScale hρR.le hρS hρ₁ hCutρ.le hSmallK hBudget E F F₁ F₂ D0 C0
      hTip hZ0 hRad hρE hDepth N W stop (fun i j => (hStop i j).le) circle
      (by simpa only [(hD0 true).1,hPar,hCutDef,hPhaseDef] using hBranch)
      (by intro tip r hr; simpa only [(hD0 tip).1,hPar,hCutDef] using hAxes tip r hr)
      hAxis0
      (by
        intro tip right
        let j := endpointLensUpper tip right
        let K := ((J.frame tip).E).collar j
        change 0 < K.start ∧ K.start < Q.C₁*ρ ∧ K.start ≤ Q.S ∧ K.stop = Q.C₁*ρ ∧
          ‖(D0 tip).Z (lensRay j K.start)-supportTip P.par (sideSign tip)‖ = ρ ∧
          K.point '' Icc 0 K.len =
            (fun r => (D0 tip).Z (lensRay j r)) '' Icc K.start (Q.C₁*ρ) ∧
          (∀ r ∈ Icc 0 Q.S, r < K.start →
            ‖(D0 tip).Z (lensRay j r)-supportTip P.par (sideSign tip)‖ < ρ) ∧
          (∀ r ∈ Icc 0 Q.S, K.start < r →
            ρ < ‖(D0 tip).Z (lensRay j r)-supportTip P.par (sideSign tip)‖) ∧
          (∀ l ∈ modelSupport ρ Q.c₁ Q.C₁ K.start Q.upper j,
            (D0 tip).Z l ∉ curvedCut (P.par 1) (supportCut P.par Xr) ∧
            endpointSupportDecayConstant Q.V Q.c₁ Q.C₁*ρ^(3/2:ℝ) ≤
              (physicalSupportPhase P.par Xr ((D0 tip).Z l)).re ∧
            ∀ z : ℝ, 0 ≤ z →
              ‖Complex.exp ((-(z:ℝ):ℂ)*physicalSupportPhase P.par Xr ((D0 tip).Z l))‖ ≤
                Real.exp (-(z*endpointSupportDecayConstant Q.V Q.c₁ Q.C₁*ρ^(3/2:ℝ))))
        rw [(hD0 tip).1, ← hTipFrame tip]
        exact (J.frame tip).bank right)
      (by
        intro right
        let Z0 := fun tip : Bool => (D0 tip).Z
        have hZD : Z0 = (fun tip => (J.frame tip).D.Z) :=
          funext (fun tip => (hD0 tip).1)
        change D8StoppedLipLabelCarriers (J.N right) (Z0 false) (Z0 true)
          ρ Q.c₁ Q.C₁ (J.stopL right) (J.stopU right)
          (endpointLensUpper false right) (endpointLensUpper true right)
          (d10NativeLowerGraph Q Z0 ρ (supportCut P.par Xr) right)
          (d10NativeCenterGraph ρ (supportCut P.par Xr) right)
          (d10NativeUpperGraph Q Z0 ρ (supportCut P.par Xr) right)
          (d10NativeFixedStart Q Z0 false) (d10NativeFixedEnd Q Z0 false)
          (-d10NativeFixedEnd Q Z0 true) (-d10NativeFixedStart Q Z0 true)
        rw [hZD]
        exact J.labels right)
  have hTubeE' (tip j : Bool) (l : ℂ)
      (hl : l ∈ modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar j).start Q.upper j) :
      (D tip).Z l ∈ U := by
    simpa only [(hD0 tip).1,hPar,hCutDef,hTubeDef] using hTubeE tip j l hl
  obtain ⟨hCont,hEnds,hRight,_,hDeriv,_,_,_⟩ := Hχ hDom
  have hDiff (y : ℝ) (hy : y ∈ Ioo (-b) b) : DifferentiableAt ℝ χ y :=
    (hDeriv y hy).differentiableAt
  have hMiss (i : D8StoppedArcIndex E N W) :
      ∀ᵐ s ∂volume.restrict ((d10StoppedSource E N W i).support),
      ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ r in 𝓝[>] (0:ℝ),
        d10StoppedProbe (E:=E) (N:=N) (R:=W) circle
          (fun _ => d8StoppedLipParent_direction) τ r i s ∉ Sasm :=
    (J.normal i).mono (fun _ hs => hs.2)
  unfold D10StoppedBoundaryReceiptsAtPoint
  refine ⟨hBudget,hTubeE',hTubeM,?_⟩
  intro c hInt hMom
  unfold D10StoppedBoundaryAtCoefficient
  exact HW E Q F F₁ F₂ Lc N W hn hn₁ hp t hX c D DC hZ hF
    J.forwardChart_analyticOnNhd hTipCart (J.slit_offCut_of_outerScales S hEbox hXr hDom hρFix)
    hρ hρb hρE hDepth hWidth hTips hCL hCU hLower hUpper hAxis S.dlo_pos S.dhi_pos
    S.C_large S.C_small hClear hCollarStop stop hStop₀ hStop hW hPhase.u_pos hPhase.h_pos
    hPhase.a_eq hPhase.b_sq hDegree hCont hEnds hRight hDiff Vm circle hCircleSign hRad hρR'
    hUC hPad hWidthPar hRadius Sasm T₀ (B.slack cM) hβ cE cM cV Ac BM BM BV B.Cnum B.Bnum
    hcE hcM hBM HT HS hda hPhase hSolve hInt hMom hDom hXr rfl hρC hρR.le hρS hρ₁ S.U_eq
    hSmallK hL hM hBudget hBranch (hAxes true) (hAxes false) J.labels J.seams J.heights
    hTubeE' hTubeM (Classical.choose_spec J.matrix) hLog hAc hBV hDampL hDampV hThreshold
    (by simpa only [max_self] using hBig) hCircleM hCircle hRay hColl hRadial hMiddle J.anchors hMiss

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_stopped_w_on_same_native_geometry_of_log_radius_choice
