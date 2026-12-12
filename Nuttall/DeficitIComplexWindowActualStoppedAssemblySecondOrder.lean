import Nuttall.DeficitISecondOrderSignBridge
import Nuttall.DeficitID10ActualNativeGeometryWindowSecondOrder
import Nuttall.DeficitID10ActualNativeGeometryPackedStoppedWOfLogRadiusChoice
import Nuttall.DeficitID10ActualNativeFixedAndEnlargedEventCalendar
import Nuttall.DeficitID10ActualNativeAxisAndVerticalCalendarReceipts
import Nuttall.DeficitID10ActualOutwardVelocity
import Nuttall.DeficitID10ActualFrameStationaryHeightMarks
import Nuttall.DeficitID10ActualNativeStationaryHeightMarks
import Nuttall.DeficitID10ActualNativeHeightFibreGeometry
import Nuttall.DeficitID10ActualNativeContourPhysicalReceipts
import Nuttall.DeficitID10ActualNativeBankRadiusLower
import Nuttall.DeficitID10ActualNativeOldCutContactsOfSplice
import Nuttall.DeficitID10ActualNativeLipCompactRightBound
import Nuttall.DeficitID10ActualNativeMiddleLocalGeometry
import Nuttall.DeficitID10ActualClosedMiddleDisplacement
import Nuttall.DeficitID10ActualNativeWallAndCapReceipts
import Nuttall.DeficitIPhysicalCanonicalInverseReflectionCommonBall
import Nuttall.DeficitIActualStoppedFirstOrderRankGuards
import Nuttall.DeficitID10ActualWronskianPhysicalBandsOfRadius

namespace Nuttall.DeficitI

open Complex Set Filter Metric MeasureTheory
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open LensEndpointActualLift LensActualEndpointSupport LensEndpointPhysicalSupport
open TruncatedDeformation CurvedRoot OuterLog LowerEndpointGraph HomogeneousRow
open EndpointPositivity AnalyticEndpointChart RightStripBoundary RightStripGlobalGraph
open RightStripGlobalGraphEnds SzegoLocalTubeBound SzegoPhysicalTube PhysicalCutClearance
open Airy Airy.Saddle
open scoped Topology Interval BigOperators Matrix ComplexConjugate

noncomputable section
set_option autoImplicit false

private theorem d10Terminal_recenter {A A' : ℂ} {F F' : ℂ→ℂ}
    {r s dlo dhi K : ℝ}
    (hA : A=A') (hF : F=F') (D : PhysicalEndpointInverseCertificate A F r s dlo dhi K) :
    ∃ D' : PhysicalEndpointInverseCertificate A' F' r s dlo dhi K,
      D'.Z=D.Z ∧ D'.Z₁=D.Z₁ := by
  subst A'
  subst F'
  exact ⟨D,rfl,rfl⟩

/-- The horizontal-offset guard is selected before the common rank,
on the same fixed Q. -/
private theorem d10Terminal_eventually_offset (Q : Scales) :
    ∀ᶠ q : ℕ in atTop,
      let ρ := 1/(Real.log (q:ℝ))^2
      Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my) ≤ Q.η := by
  let A := Q.V*Q.c₁+Q.V*((Q.V*Q.c₁)/Q.my)
  have hA : 0<A := by dsimp only [A]; positivity [Q.V_pos,Q.c₁_pos,Q.my_pos]
  filter_upwards [eventually_log_radius_lt_chart_radius (div_pos Q.η_pos hA)] with q hq
  let ρ := 1/(Real.log (q:ℝ))^2
  have hh : ρ*A<Q.η := (lt_div_iff₀ hA).mp hq
  change Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my) ≤ Q.η
  have hEq : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)=ρ*A := by
    dsimp only [A]
    ring
  rw [hEq]
  exact hh.le

private theorem d10Terminal_eventually_offset_cube (Q : Scales) :
    ∀ᶠ q : ℕ in atTop,
      let ρ := 1/(Real.log (q:ℝ))^3
      Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my) ≤ Q.η := by
  filter_upwards [d10Terminal_eventually_offset Q, eventually_logCube_radius_pos_le_square]
    with q hs hr
  have hC := mul_le_mul_of_nonneg_left hr.2 Q.c₁_pos.le
  have hV := mul_le_mul_of_nonneg_left hC Q.V_pos.le
  have hD := div_le_div_of_nonneg_right hV Q.my_pos.le
  exact (add_le_add hV (mul_le_mul_of_nonneg_left hD Q.V_pos.le)).trans hs

private theorem d10Terminal_modelSupport_mono {ρ c₁ C₁ start s t : ℝ}
    {j : Bool} (hst : s≤t) :
    modelSupport ρ c₁ C₁ start s j ⊆ modelSupport ρ c₁ C₁ start t j := by
  intro z hz
  rcases hz with hz|⟨u,hu,rfl⟩
  · exact Or.inl hz
  · exact Or.inr ⟨u,⟨hu.1,hu.2.trans hst⟩,rfl⟩

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
/-- The eventual physical nonvanishing window, with the same chosen contour,
the same native inverse and the same coefficient in every analytic receipt. -/
theorem complexWindowNonzeroSecondOrder1400_of_actual_stopped_geometry {η : ℝ}
    (hη : 0<η) : ComplexWindowNonzeroSecondOrder1400 η := by
  classical
  let C₀ := D10StoppedWScales.Cbox
  let E₀ := D10StoppedWScales.Ebox
  have hE₀ : 0≤E₀ := (mellinEpsilonUpper_pos (by norm_num : (0:ℝ)<1400)).le
  obtain ⟨rCircle,hrCircle,hPoint⟩ :=
    D10ActualStoppedContour.wronskian_ne_zero_of_same_W_actual_growing_bands_of_literal_mellin_moments_and_geometry_of_radius C₀ E₀ hE₀
  obtain ⟨ηcal,hηcal,hCalendar⟩ := exists_actual_native_fixed_and_enlarged_event_calendar C₀ E₀ hE₀
  let cap := min rCircle ηcal
  have hcap : 0<cap := lt_min hrCircle hηcal
  let circle : Bool→ℝ := fun _ => 1
  have hCircleSign (tip : Bool) : circle tip=1 ∨ circle tip= -1 := Or.inl rfl
  obtain ⟨Xr,hAnchor⟩ := exists_rightAnchor C₀ E₀ hE₀
  obtain ⟨δ,L,S,UC,hδ,hL,hMpos,hM,hGeo⟩ :=
    exists_complex1400_actual_native_geometry_window_secondOrder_same_anchor hη hcap
      (show (0:ℝ)<1 from zero_lt_one) circle hCircleSign hAnchor
  let Q := S.Q
  let M := d10ActualUniformTubeWidth Q
  let Kmax := Xr+endpointRMax C₀
  obtain ⟨cM,hcM,rW,hrW,NW,hNW,hPacked⟩ :=
    exists_actual_stopped_w_on_same_native_geometry_of_log_radius_choice (δ:=δ) S UC hL.le hAnchor
  obtain ⟨NO,hOffRank⟩ := eventually_atTop.1 (d10Terminal_eventually_offset_cube Q)
  let nAfter := max NW NO
  let capAll := min cap rW
  obtain ⟨n,hn,hnAfter,hNative⟩ := hGeo capAll (lt_min hcap hrW) nAfter
  unfold ComplexWindowNonzeroSecondOrder1400
  refine eventually_atTop.2 ⟨n,?_⟩
  intro q hnq p hqp hpTop t ht hπ htTop
  have hN : nAfter≤q := hnAfter.trans hnq
  have hWq : NW≤q := (le_max_left NW NO).trans hN
  have hOq : NO≤q := (le_max_right NW NO).trans hN
  obtain ⟨hq,hX,a,b,u,h,R,hDegree,hLamLo,hLamHi,hε,hd,hClear,hEqH,hEqU,ha,hb₂,hSolve,hP,HT,HS,
    hq₁,hρA,hρAll,hρ,hρR₂,hρS₂,hKSmall,hρ₁,hρOp,hShort,hρR₀,hWidthStrict,hDepthStrict,
    hCutQ,hTiny,hPad,hWidth,hρb,hLeft,J,hSingle⟩ :=
    hNative q hnq p hqp hpTop t ht htTop
  let lam := (p:ℝ)/(q:ℝ)
  let ε := (mellinW q (thetaScale t) hq hX)⁻¹
  let d := 4*(q:ℝ)*ε
  let ρ := 1/(Real.log (q:ℝ))^3
  have hρAfter : ρ < cap := hρAll.trans_le (min_le_left _ _)
  have hρW : ρ < rW := hρAll.trans_le (min_le_right _ _)
  let χ := closedZeroCoordinate a b u h R lam ε Xr
  let P : PhaseParameterVector := ![a,b,u,h,R,lam,ε]
  let ell := upperVerticalGConstant a u h R lam ε
  let G₀ := J.contour
  let E := G₀.E
  let D := fun tip : Bool => (J.frame tip).D
  let F₁ := fun tip : Bool => d10FrameDeriv P tip (E tip).chart.tip
  let F₂ := fun tip : Bool => d10FrameSecond P tip (E tip).chart.tip
  let Lc := d10FrameChart P
  let stop := fun tip right : Bool => if tip then J.stopU right else J.stopL right
  let Z := fun tip : Bool => (E tip).chart.Z
  let gL := d10NativeLowerGraph Q Z ρ χ
  let graphC := d10NativeCenterGraph ρ χ
  let gU := d10NativeUpperGraph Q Z ρ χ
  let lL : Bool→ℝ := fun _ => d10NativeFixedStart Q Z false
  let rL : Bool→ℝ := fun _ => d10NativeFixedEnd Q Z false
  let u₀ : Bool→ℝ := fun _ => -d10NativeFixedEnd Q Z true
  let u₁ : Bool→ℝ := fun _ => -d10NativeFixedStart Q Z true
  have hp : 0<p := hq.trans hqp
  have hpε : 0<P 6 := hε
  have DP : PhaseData a b u h R lam ε := (saddleParamDomain_inputs hE₀ hP).1
  have hDepth : Q.V*Q.S≤b := S.depth_lo.trans (S.depth_box.trans
    (by simpa [parameterLower] using hP.1.1 (1:Fin 7)))
  obtain ⟨_,_,Hχ⟩ := exists_same_anchor_closedZero_preparation hE₀ hAnchor
  obtain ⟨hχc,hEnds,hRight,hEvenClosed,hχ₁,hχ₁C,hχ₂,_⟩ := Hχ hP
  have hEven (y : ℝ) (hy : y∈Ioo (-b) b) : χ (-y)=χ y :=
    hEvenClosed y ⟨hy.1.le,hy.2.le⟩
  have hOffset : Q.V*(Q.c₁*ρ)+Q.V*((Q.V*(Q.c₁*ρ))/Q.my)≤Q.η := hOffRank q hOq
  have hρR : ρ≤Q.R := by linarith only [hρR₂,hρ.1]
  have hρS : Q.U*ρ≤Q.S := by nlinarith only [hρS₂,mul_nonneg Q.U_pos.le hρ.1.le]
  have hρRstrict : ρ<Q.R := by linarith only [hρR₂,hρ.1]
  have hρE (tip : Bool) : (E tip).ρ=ρ := (J.frame tip).radius
  have hRadius (tip : Bool) : (E tip).chart.R=Q.S := (J.frame tip).modelRadius
  have hCircle (tip : Bool) : (E tip).ρ≤rCircle := by
    rw [hρE tip]
    exact hρAfter.le.trans (min_le_left _ _)
  have hρη : ρ≤ηcal := hρAfter.le.trans (min_le_right _ _)
  have hCut (tip : Bool) : Q.C₁*(E tip).ρ<Q.S := by rw [hρE tip]; exact hCutQ
  have hZ (tip : Bool) : (E tip).chart.Z=(D tip).Z := (J.frame tip).Z_eq
  have hZfun : Z=(fun tip => (D tip).Z) := funext hZ
  have C (tip : Bool) : Chart Q (E tip).chart.tip (G₀.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip) := (J.frame tip).C
  have hAxis (tip : Bool) (v : ℝ) (hv : v∈Icc 0 Q.S) :
      (E tip).chart.Z (-(v:ℂ))∈curvedCut b χ := by
    rw [hZ tip]
    exact (J.frame tip).axisCut v hv
  have hTip (tip : Bool) : (E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    change (J.frame tip).E.chart.tip=cartPoint a (if tip then b else -b)
    rw [(J.frame tip).center]
    cases tip <;> apply Complex.ext <;>
      simp [d8CircleCenter,cauchyD8CircleCenter,cartPoint,Complex.mul_re,Complex.mul_im]
  have hAim : (E true).chart.tip.im=b := by rw [hTip true]; simp [cartPoint,Complex.mul_im]
  have hBim : (E false).chart.tip.im= -b := by rw [hTip false]; simp [cartPoint,Complex.mul_im]
  have hKSingle (tip : Bool) : ∃ z : ℂ, curvedCut b χ ∩
      {w : ℂ | ‖w-cartPoint a (if tip then b else -b)‖=ρ}={z} := by
    rw [← hTip tip]
    exact hSingle tip
  have hTipsSep (tip : Bool) : 2*b≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖ := by
    have HH := Complex.abs_im_le_norm ((E tip).chart.tip-(E (!tip)).chart.tip)
    cases tip
    · simp only [Bool.not_false,Complex.sub_im,hAim,hBim] at HH
      exact (by linarith only [neg_le_abs (-b-b)] : 2*b ≤ abs (-b-b)).trans HH
    · simp only [Bool.not_true,Complex.sub_im,hAim,hBim] at HH
      exact (by linarith only [le_abs_self (b-(-b))] : 2*b ≤ abs (b-(-b))).trans HH
  have hA := d8ActualFixedWindow_axis_anchors_and_middle_band (C true) (C false) hAim hBim
  have hLower : (E false).chart.tip.im≤((E false).chart.Z (-(Q.t₀:ℂ))).im := by
    rw [hBim,hZ false]
    exact hA.1
  have hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im≤(E true).chart.tip.im := by
    rw [hAim,hZ true]
    exact hA.2.1
  have hUpperS : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
  have hTurn : 2*(Q.C₁*ρ)≤Q.S :=
    (J.stopLower false).1.trans ((J.stops false).1.2.trans hUpperS).le
  have hUC : Q.U<Q.C₁ := by rw [S.U_eq]; linarith only [S.dhi_pos,S.C_large]
  obtain ⟨hOrder,hMid⟩ := J.closed_middle_height_and_displacement hDepth hρ
  have hLipCut := J.native_bank_disjoint_old_cut_of_splice_displacement hρ
  have hLipRad := J.native_bank_radius_lower_of_operator_radius S.dhi_pos S.C_small S.C_large hDepth hρOp
  have hFrames := J.disjoint_frame_envelopes S.dhi_pos S.C_large hρ hDepth
  obtain ⟨hLipC,Xgeom,hCenter,hRail⟩ := J.lip_isCompact_and_common_right_bound hρ.1 S.C_small hDepth
  have hStop (tip right : Bool) :
      let s := stop tip right
      2*(G₀.Q.C₁*ρ) ≤ s ∧ s ≤ G₀.Q.S ∧
        ((D tip).Z (lensHorizontal (G₀.Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
          d8ActualStoppedLensSeam G₀.E G₀.Q tip := by
    exact J.stop_height_receipt tip right
  have hCollar (tip right : Bool) :
      ((E tip).collar (endpointLensUpper tip right)).stop=Q.C₁*ρ :=
    (J.frame tip).collarStop (endpointLensUpper tip right)
  obtain ⟨hActualStart,hUpperPhase⟩ := J.collar_start_and_upper_phase_receipts (show P 6=ε from rfl)
  have hLo (right : Bool) : lL right=d8ActualStoppedLensSeam E Q false := rfl
  have hHi (right : Bool) : u₁ right=d8ActualStoppedLensSeam E Q true := by
    simp only [u₁,d10NativeFixedStart,d10NativeFixedEdge,d8ActualStoppedLensSeam,if_true,Z,neg_add,sub_eq_add_neg] <;> ring
  have hMiddleEnds : ∀ right, lL right=d8ActualStoppedLensSeam E Q false ∧
      u₁ right=d8ActualStoppedLensSeam E Q true := fun right => ⟨hLo right,hHi right⟩
  have hMiddleGraph (right : Bool) :
      d8LipMiddleAbscissa (rL right) (u₀ right) (gL right) (graphC right) (gU right)=
      d8ActualStoppedLensMiddleAbscissa E Q ρ χ right := rfl
  have hLabels (right : Bool) :
      D8StoppedLipLabelCarriers (J.N right) (E false).chart.Z (E true).chart.Z
        ρ Q.c₁ Q.C₁ (stop false right) (stop true right)
        (endpointLensUpper false right) (endpointLensUpper true right)
        (gL right) (graphC right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right) := by
    change D8StoppedLipLabelCarriers (J.N right) (Z false) (Z true)
      ρ Q.c₁ Q.C₁ (J.stopL right) (J.stopU right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (d10NativeLowerGraph Q Z ρ χ right) (graphC right)
      (d10NativeUpperGraph Q Z ρ χ right) (d10NativeFixedStart Q Z false)
      (d10NativeFixedEnd Q Z false) (-d10NativeFixedEnd Q Z true) (-d10NativeFixedStart Q Z true)
    rw [hZfun]
    exact J.labels right
  have hMiddleData (right : Bool) : D8LipMiddleData (gL right) (graphC right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right) := by
    change D8LipMiddleData (d10NativeLowerGraph Q Z ρ χ right) (graphC right)
      (d10NativeUpperGraph Q Z ρ χ right) (d10NativeFixedStart Q Z false)
      (d10NativeFixedEnd Q Z false) (-d10NativeFixedEnd Q Z true) (-d10NativeFixedStart Q Z true)
    rw [hZfun]
    exact d8ActualFixedWindow_middleData (ρ:=ρ) (C true) (C false) hAim hBim hDepth χ right
  let Lu := chartL (supportH P 1) ((Real.pi:ℂ)*I)
  let Ll := chartL (supportH P (-1)) (-((Real.pi:ℂ)*I))
  have hLu : Lc true=Lu := by simp [Lc,Lu,d10FrameChart,supportChart,supportKappa,sideSign]
  have hLl : Lc false=Ll := by simp [Lc,Ll,d10FrameChart,supportChart,supportKappa,sideSign]
  obtain ⟨DU,hDU,hDU₁⟩ := d10Terminal_recenter (hTip true) hLu (D true)
  obtain ⟨DL,hDL,hDL₁⟩ := d10Terminal_recenter (hTip false) hLl (D false)
  have CU : Chart Q (cartPoint a b) (G₀.F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1 := by
    rw [hDU,hDU₁]
    have htU : (E true).chart.tip = cartPoint a b := by simpa using hTip true
    rw [← htU]
    exact C true
  have CL : Chart Q (cartPoint a (-b)) (G₀.F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1) := by
    rw [hDL,hDL₁]
    have htL : (E false).chart.tip = cartPoint a (-b) := by simpa using hTip false
    rw [← htL]
    exact C false
  have hCanonU : cartPoint a b=endpointPoint a b 1 := by
    apply Complex.ext <;> simp [cartPoint,endpointPoint,Complex.mul_re,Complex.mul_im]
  have hCanonL : cartPoint a (-b)=endpointPoint a b (-1) := by
    apply Complex.ext <;> simp [cartPoint,endpointPoint,Complex.mul_re,Complex.mul_im]
  obtain ⟨DU',hDU',_⟩ := d10Terminal_recenter hCanonU (rfl : Lu=Lu) DU
  obtain ⟨DL',hDL',_⟩ := d10Terminal_recenter hCanonL (rfl : Ll=Ll) DL
  have hSPos : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hFReflection := physical_canonical_endpoint_inverse_height_reflection_on_common_ball
    DP.a_nonneg DP.b_pos DP.u_pos DP.h_pos.le DP.R_pos hε.le hSPos S.qR_pos DU' DL'
  have hInv : ∀ z∈ball (0:ℂ) Q.S, DL.Z (conj z)=conj (DU.Z z) := by
    simpa only [hDU',hDL'] using hFReflection.1
  have hReflect : ∀ᶠ l in 𝓝 (0:ℂ), (D false).Z (conj l)=conj ((D true).Z l) := by
    simpa only [hDU',hDL',hDU,hDL] using hFReflection.2
  have hFU : G₀.F true=fun z => Lu (z-cartPoint a b) := by
    funext z
    change Lc true (z-(E true).chart.tip)=Lu (z-cartPoint a b)
    have htU : (E true).chart.tip = cartPoint a b := by simpa using hTip true
    rw [hLu,htU]
  let μ := S.mx/Q.V
  obtain ⟨hμ,hCurv,hVelocity⟩ :=
    D10ActualNativeGeometry.outward_velocity_and_curvature_of_outerScales S hP hρ.1.le hρA J
  have hOutAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re := by
    rw [hDU₁]
    exact hVelocity true
  obtain ⟨hSeed,Sframe,hFrameFin,hFrame⟩ := J.frame_stationary_height_marks hE₀ hP hpε
  obtain ⟨Sstat,hSstat,hStat⟩ :=
    J.stationary_height_marks_of_frame hρ.1 S.C_small S.dlo_pos S.dhi_pos Sframe hFrameFin hFrame
  obtain ⟨hAxisInside,hVclear⟩ :=
    J.axis_and_short_vertical_calendar_receipts (μ:=μ)
      hρ.1 hρR₂.le hρS₂ S.dhi_pos S.C_large hCutQ.le DP.b_pos hμ hCurv
      hEnds hχc hSingle hVelocity
  obtain ⟨exit,marks₀,hBase,hRay₀,hCircle₀,hVert₀,hEnds₀,hStat₀,hContact₀,hAxis₀,
      marks,hGrow,hEndpointY,hSeamY,hCross,hKCross,hVCross⟩ :=
    hCalendar hP hAnchor J hρOp hρη S.dhi_pos S.C_small S.C_large hDepth
      hSeed hAxisInside hVclear Sstat hSstat hStat
  have hZero : (0:ℝ)∈marks := hGrow hBase.1
  have hTipsY : -b∈marks ∧ b∈marks := ⟨hGrow hBase.2.1,hGrow hBase.2.2⟩
  have hTipY (tip : Bool) : (E tip).chart.tip.im∈marks := by
    cases tip
    · rw [hBim]; exact hTipsY.1
    · rw [hAim]; exact hTipsY.2
  have hFib (y : ℝ) (j : D8StoppedArcIndex E J.N J.R) :=
    J.native_height_fibres_finite hE₀ hP hpε hρ.1 S.C_small S.dlo_pos S.dhi_pos
      (Set.finite_singleton y) j
  let PW : D10StoppedWPoint q p t :=
    { hn := hq, hp := hp, ht := ht, hX := hX, a := a, b := b, u := u, h := h, R := R }
  let SW := d10StoppedWScales_of_actual_outerScales S UC δ L hL.le
  have hPackedAt := hPacked hWq PW ρ (Or.inr rfl) hq₁ hρW hρ hρR₂ hρS₂ hKSmall hρ₁
    hWidthStrict hCutQ hTiny hPad hWidth hP hSolve hClear.le HT HS hCircleSign J
  obtain ⟨hBudget,hTubeE,hTubeM,hWAt⟩ := hPackedAt
  have htModel (tip j : Bool) (z : ℂ)
      (hz : z∈modelSupport ρ Q.c₁ Q.C₁ ((E tip).collar (endpointLensUpper tip j)).start
        (stop tip j) (endpointLensUpper tip j)) :
      (E tip).chart.Z z∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    have hs : stop tip j≤Q.upper := by
      cases tip
      · exact (J.stops j).1.2.le
      · exact (J.stops j).2.2.le
    rw [hZ tip]
    exact hTubeE tip (endpointLensUpper tip j) z (d10Terminal_modelSupport_mono hs hz)
  have htMiddle (j : Bool) (z : ℂ)
      (hz : z∈graphPoint (d8LipMiddleAbscissa (rL j) (u₀ j) (gL j) (graphC j) (gU j)) ''
        Icc (lL j) (u₁ j)) :
      z∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    rw [hMiddleGraph j,hLo j,hHi j] at hz
    exact (hTubeM j z hz).1
  have hInt (c : Fin p→ℂ) (hm : D10LiteralMomentZero q p a b d ε χ c) :=
    (actual_mellin_raw_density_and_far_field_of_literal_moments_of_radius
      hq hp t hX (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) (χ:=χ) (ρ:=ρ) c hρ.1.le
      HT HS hClear.le hm).1
  let H := G₀.H q p a b u h R lam d ε ρ χ ell
  have hW : ∀ c : Fin p→ℂ, c≠0 → D10LiteralMomentZero q p a b d ε χ c →
      Σ β : ℝ, D10NativeBoundaryData E J.N J.R (q:ℝ) ρ β G₀.Sasm (H c) := by
    intro c hc hm
    have hw := hWAt c (hInt c hm) hm
    unfold D10StoppedBoundaryAtCoefficient at hw
    let W := Classical.choose (Classical.choose_spec (Classical.choose_spec hw))
    exact ⟨SW.slack cM,W⟩
  have hCaps (c : Fin p→ℂ) (hm : D10LiteralMomentZero q p a b d ε χ c) :=
    J.wall_and_cap_receipts_of_raw_density hE₀ hAnchor hP hq t hX c hDegree
      hρ hρb hDepth S.C_small hρR hρS hM hPad hWidth hδ hL.le HT HS hClear.le (hInt c hm)
  have hMiddle : ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (g false) y ∧ ContinuousAt (g true) y ∧ ContinuousAt χ y ∧
        g false y<χ y ∧ χ y<g true y := by
    exact J.middle_local_continuity_and_strict_order hρ hDepth
      (fun y hy => (hχ₁ y hy).continuousAt)
  exact hPoint G₀ hCircle F₁ F₂ Lc (q:=q) (p:=p) hq t hX
    DP.u_pos DP.h_pos DP.b_pos hρ.1 ha hb₂ hDegree hDepth hρb hLeft
    hχ₁ hχ₁C hχ₂ hTip hρE D C hZ hRadius hCut hSeed S.C_small hAxis
    (fun _ _ => rfl) hFrames S.dhi_pos S.C_large hLipCut hLipRad hEvenClosed
    Xgeom hCenter hRail hLipC hAnchor hP rfl rfl rfl rfl rfl rfl rfl
    hρ hρR hρS hM hPad hWidth hOrder hEven hδ hL.le hp marks hZero stop hStop hCollar
    gL graphC gU lL rL u₀ u₁ hLabels hMiddleData hχc hEnds hRight htModel htMiddle hTipsSep
    hTiny hTurn hWidth hρRstrict hWidthStrict hLower hUpper hUC hCutQ.le hMiddleGraph hMiddleEnds
    rfl hq₁ (fun _ => S.U_eq) hρR₂.le hρS₂ hρ₁ hCutQ hKSmall hReflect
    DU DL CU CL hInv hDU.symm hDL.symm hFU S.dhi_pos hμ hOutAxis hCurv
    hKSingle hMiddle exit hTipsY hTipY hEndpointY
    (fun tip => by
      have hh : (E tip).chart.tip.im - (E tip).ρ ∈ marks₀ ∧
          (E tip).chart.tip.im + (E tip).ρ ∈ marks₀ := hCircle₀ tip
      rw [hρE tip] at hh
      exact ⟨hGrow hh.1,hGrow hh.2⟩)
    (fun tip => hGrow (hRay₀ tip)) hSeamY hOffset hActualStart
    rfl rfl rfl HT HS hClear.le hSolve hMid hFib DP hW hUpperPhase hBudget
    (fun c _ hm => (hCaps c hm).1) (fun c _ hm => (hCaps c hm).2.1)
    (fun c _ hm => (hCaps c hm).2.2)
    (fun i j hij z hz => hGrow (hContact₀ i j hij z hz)) hCross hKCross hVCross
    (fun i => ⟨hGrow (hEnds₀ i).1,hGrow (hEnds₀ i).2⟩)
    (fun j s hs hzero => hGrow (hStat₀ j s hs hzero))
    (fun tip bank => by
      obtain ⟨he,hEq,hStart,hEnd,hStatAux⟩ := hAxis₀ tip bank
      exact ⟨he,hEq,hGrow hStart,hGrow hEnd,fun s hs hzero => hGrow (hStatAux s hs hzero)⟩)

/-- The actual cubic-radius nonvanishing supplies the checked §10 sign bridge. -/
theorem eventually_deficit_second_order_of_actual_stopped_geometry
    (η : ℝ) (hη : 0<η) :
    ∀ᶠ r : ℕ in atTop,
      2 * (r : ℝ) / (Real.log (r : ℝ) - Real.log (Real.log (r : ℝ)) +
        1 - Real.log Real.pi + η) ≤
      2 * (r : ℝ) - ((kernelIntegrationOrder r).toNat : ℝ) :=
  eventually_secondOrder_deficit_of_nonzero_windows
    (fun δ hδ => complexWindowNonzeroSecondOrder1400_of_actual_stopped_geometry hδ) η hη

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.complexWindowNonzeroSecondOrder1400_of_actual_stopped_geometry
#print axioms Nuttall.DeficitI.eventually_deficit_second_order_of_actual_stopped_geometry
