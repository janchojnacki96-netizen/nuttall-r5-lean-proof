import Nuttall.DeficitID10ActualStoppedBoundaryWithJumpFields
import Nuttall.DeficitID10ActualNativeGeometryContour
import Nuttall.DeficitID10RetainedInverseSlitAndAnalytic
import Nuttall.DeficitIActualStoppedSameAnchorGraphPreparation

/-! Read the packed quantitative boundary on the actual stopped
geometry chosen by the native window. None of the packed fields
selects a second frame, operator, phase, or candidate coefficient. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric Filter MeasureTheory
open LensCommonCollar LensHorizontalOverlap LensEndpointActualLift EndpointPositivity
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open scoped Topology

set_option autoImplicit false

/-- Fixed before rank, joining the already chosen outer and central
scales to the literal D574 numeric constants. -/
def d10StoppedWScales_of_actual_outerScales
    {C E₀ Xr rExtra R₀ : ℝ} (S : D10ActualOuterScales C E₀ Xr rExtra)
    (UC : D8CentralNativeUniformData C E₀ Xr R₀) (δ L : ℝ) (hL : 0 ≤ L) :
    D10StoppedWScales := by
  have hM := d10ActualUniformTubeWidth_gt S.Q
  have ha : S.Q.V*(2*S.Q.C₁) < d10ActualUniformTubeWidth S.Q :=
    ((le_max_left (S.Q.V*(2*S.Q.C₁)) (S.Q.c₁/S.Q.m)).trans
      (le_max_right (1:ℝ) _)).trans_lt hM
  have hb : S.Q.c₁/S.Q.m < d10ActualUniformTubeWidth S.Q :=
    ((le_max_right (S.Q.V*(2*S.Q.C₁)) (S.Q.c₁/S.Q.m)).trans
      (le_max_right (1:ℝ) _)).trans_lt hM
  have hc : (1:ℝ) < d10ActualUniformTubeWidth S.Q := (le_max_left _ _).trans_lt hM
  exact
    { Q := S.Q
      Xr := Xr
      δ := δ
      L := L
      M := d10ActualUniformTubeWidth S.Q
      dlo := S.dlo
      dhi := S.dhi
      rFix := S.rFix
      Cnum := d10NativeCountConstant S.Q R₀ S.dlo S.dhi UC.countCap
      Bnum := d8ActualEntryCap S.Q S.dlo S.dhi (d10NativeMiddleSpeed S.Q R₀ UC.speedCap)
      hFix := S.rFix_pos
      hL := hL
      hdlo := S.dlo_pos
      hdhi := S.dhi_pos
      hSmall := S.C_small
      hLarge := S.C_large
      hU := S.U_eq
      hV := S.V_eq
      hME := by
        rw [show 2*S.Q.V*S.Q.C₁ = S.Q.V*(2*S.Q.C₁) by ring]
        exact ha
      hMM := max_lt_iff.mpr ⟨hb,hc⟩ }

/-- The cutoff supplied here can be passed to the still-uninstantiated
native window as its nAfter argument. -/
theorem exists_actual_stopped_w_window_from_outerScales
    {Xr rExtra R₀ : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (δ L : ℝ) (hL : 0 ≤ L)
    (hXr : RightAnchor D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr) :
    ∃ cM > 0, ∃ N₀ : ℕ, 0 < N₀ ∧
      (∀ n : ℕ, N₀ ≤ n → 1/(Real.log (n:ℝ))^2 < S.rFix) ∧
      D10StoppedWPackedWindow (d10StoppedWScales_of_actual_outerScales S UC δ L hL) cM N₀ :=
  exists_actual_firstOrder_stopped_boundary_with_proved_jump_fields_and_receipts
    (d10StoppedWScales_of_actual_outerScales S UC δ L hL) hXr

/-- Keep J.contour literally; T₀ is selected from J.matrix on the
same E/N/R and does not depend on any coefficient. -/
def D10ActualNativeGeometry.toStoppedWNative
    {Xr rExtra R₀ δ L : ℝ} {n p : ℕ} {t : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (hL : 0 ≤ L) (P : D10StoppedWPoint n p t) {circle : Bool→ℝ}
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi Xr P.ρ R₀ UC.speedCap UC.countCap P.par circle) :
    D10StoppedWNative (d10StoppedWScales_of_actual_outerScales S UC δ L hL) P :=
  let G := J.contour
  { E := G.E
    F := G.F
    F₁ := fun tip => d10FrameDeriv P.par tip (G.E tip).chart.tip
    F₂ := fun tip => d10FrameSecond P.par tip (G.E tip).chart.tip
    N := G.N
    W := G.R
    D := fun tip => (J.frame tip).D
    Vm := d10NativeMiddleSpeed S.Q R₀ UC.speedCap
    stop := fun tip => if tip then J.stopU else J.stopL
    circle := circle
    Sasm := G.Sasm
    T₀ := Classical.choose J.matrix }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem D10ActualNativeGeometry.stoppedWNativeReceipts
    {Xr rExtra R₀ δ L : ℝ} {n p : ℕ} {t : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (hL : 0 ≤ L) (P : D10StoppedWPoint n p t)
    (hXr : RightAnchor D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr)
    (hDom : P.par ∈ saddleParamDomain D10StoppedWScales.Cbox D10StoppedWScales.Ebox)
    (hρ : P.ρ ∈ Ioc 0 S.rFix) {circle : Bool→ℝ}
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi Xr P.ρ R₀ UC.speedCap UC.countCap P.par circle) :
    D10StoppedWNativeReceipts (d10StoppedWScales_of_actual_outerScales S UC δ L hL) P
      (J.toStoppedWNative S UC (δ:=δ) hL P) := by
  have hE₀ : 0 ≤ D10StoppedWScales.Ebox :=
    (mellinEpsilonUpper_pos (by norm_num : (0:ℝ) < 1400)).le
  have hTip (tip : Bool) : (J.frame tip).E.chart.tip = supportTip P.par (sideSign tip) := by
    rw [(J.frame tip).center]
    cases tip <;> simp [supportTip,endpointPoint,d8CircleCenter,cauchyD8CircleCenter,sideSign]
  have hb : D10StoppedWScales.bmin ≤ P.par 1 := by
    simpa [D10StoppedWScales.bmin,parameterLower] using hDom.1.1 (1 : Fin 7)
  obtain ⟨s,hs,Hχ⟩ := exists_same_anchor_closedZero_preparation hE₀ hXr
  obtain ⟨hCont,hEnds,hRight,_,hDeriv,_,_,_⟩ := Hχ hDom
  refine
    { DC := fun tip => (J.frame tip).C
      hZ := fun tip => (J.frame tip).Z_eq
      hF := fun _ _ => rfl
      hChartA := J.forwardChart_analyticOnNhd
      hTip := hTip
      hCutSlit := J.slit_offCut_of_outerScales S hE₀ hXr hDom hρ
      hρE := fun tip => (J.frame tip).radius
      hDepth := S.depth_lo.trans (S.depth_box.trans hb)
      hAxis := ?_
      hStop₀ := ?_
      hStop := ?_
      hW := ?_
      hχc := hCont
      hEnds := hEnds
      hRight := hRight
      hχ := fun y hy => (hDeriv y hy).differentiableAt
      hCircleSign := hCircle
      hRad := ?_
      hBranch := (J.frame true).slitPhase
      hAxes := fun tip => (J.frame tip).axisCut
      hBank := ?_
      hLabels := J.labels
      hSeams := J.seams
      hHeight := J.heights
      hMatrix := Classical.choose_spec J.matrix
      hAnch := J.anchors
      hMiss := ?_ }
  · intro tip r hr
    change graphPoint (supportCut P.par Xr) ((J.frame tip).E.chart.Z (-(r:ℂ))).im =
      (J.frame tip).E.chart.Z (-(r:ℂ))
    rw [(J.frame tip).Z_eq]
    exact (J.frame tip).axisGraph r hr
  · intro tip right
    cases tip
    · exact (J.stopLower right).1
    · exact (J.stopLower right).2
  · intro tip right
    cases tip
    · exact (J.stops right).1.2
    · exact (J.stops right).2.2
  · intro right tip par
    cases tip
    · exact (J.radial right par).1
    · exact (J.radial right par).2
  · intro tip
    change (J.frame tip).E.o = d8CircleRadial tip
    cases tip
    · simpa [d8CircleRadial] using (J.frame false).orientation
    · simpa [d8CircleRadial] using (J.frame true).orientation
  · intro tip right
    have hp1 : P.par 1 = P.b := rfl
    dsimp only [D10StoppedWPoint.cut, D10StoppedWScales.cE,
      D10ActualNativeGeometry.toStoppedWNative, D10ActualNativeGeometry.contour,
      d10StoppedWScales_of_actual_outerScales]
    simpa only [hTip tip, hp1] using (J.frame tip).bank right
  · intro i
    exact (J.normal i).mono (fun _ hs => hs.2)

/-- Realize the previously fixed quantitative window on the exact
J at this saddle. Calendar, singular coefficient and period data
are not assumptions of the native receipt. -/
theorem D10ActualNativeGeometry.stoppedW_of_packedWindow
    {Xr rExtra R₀ δ L cM : ℝ} {N₀ n p : ℕ} {t : ℝ}
    (S : D10ActualOuterScales D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr rExtra)
    (UC : D8CentralNativeUniformData D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr R₀)
    (hL : 0 ≤ L) (P : D10StoppedWPoint n p t)
    (hXr : RightAnchor D10StoppedWScales.Cbox D10StoppedWScales.Ebox Xr)
    (hρ : P.ρ ∈ Ioc 0 S.rFix) {circle : Bool→ℝ}
    (hCircle : ∀ tip, circle tip = 1 ∨ circle tip = -1)
    (J : D10ActualNativeGeometry S.Q S.dlo S.dhi Xr P.ρ R₀ UC.speedCap UC.countCap P.par circle)
    (H : D10StoppedWPackedWindow (d10StoppedWScales_of_actual_outerScales S UC δ L hL) cM N₀)
    (hn : N₀ ≤ n)
    (HP : D10StoppedWPhysicalReceipts (d10StoppedWScales_of_actual_outerScales S UC δ L hL) P) :
    D10StoppedBoundaryReceiptsAtPoint S.Q n p t P.a P.b P.u P.h P.R P.lam P.d P.ε P.ρ
      ((d10StoppedWScales_of_actual_outerScales S UC δ L hL).slack cM) (supportCut P.par Xr) P.level
      D10StoppedWScales.Cbox D10StoppedWScales.Ebox δ (Xr+endpointRMax D10StoppedWScales.Cbox)
      L (d10ActualUniformTubeWidth S.Q) J.contour.E J.contour.F J.N J.R
      (fun tip => (J.frame tip).D.Z) circle J.contour.Sasm (Classical.choose J.matrix) := by
  unfold D10StoppedWPackedWindow at H
  exact H n p t hn P (J.toStoppedWNative S UC (δ:=δ) hL P) HP
    (J.stoppedWNativeReceipts S UC (δ:=δ) hL P hXr HP.hDom hρ hCircle)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_stopped_w_window_from_outerScales
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.toStoppedWNative
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.stoppedWNativeReceipts
#print axioms Nuttall.DeficitI.D10ActualNativeGeometry.stoppedW_of_packedWindow
