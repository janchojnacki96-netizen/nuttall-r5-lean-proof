import Nuttall.DeficitIIFirstModeCentralRawBankWholeSupport
import Nuttall.DeficitIIFirstModeSpliceRawBankFromPhysicalLabels
import Nuttall.DeficitIIFirstModeSpliceNonrealWindows
import Nuttall.DeficitID10ActualNativeGeometryContour

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation
open SzegoLocalTubeBound PhysicalCutClearance LensGlobalBlend
open scoped Matrix ComplexConjugate Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- Uniformly select the same physical central and splice bank formulas
on all three middle labels of the realized native contour. -/
theorem firstMode_actual_native_middle_raw_bank_memLp_whole_support
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    {q p : ℕ} {u h R lam d Xr L η B K S : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) S) (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d)
    (hρ : ε^8 ∈ Ioc 0 Q.ρmax) (hR : ε^8 ≤ R) (hS : (2*max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hCross : 0 < supportCut par X 0 - ε^8)
    (ha : par 0 = u-h) (hb₂ : (par 1)^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c))
    (hCentralL : c64CentralLo J.contour < 0) (hCentralU : 0 < c64CentralHi J.contour)
    (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count) :
    let G := J.contour
    let χ := supportCut par X
    let j : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R j
    ∀ tag : Option Bool,
      let bank := fun s => firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c
        (upperVerticalGConstant (par 0) u h R lam ε) tag (A.point s)
      ContinuousOn bank A.support ∧ MemLp bank 2 (volume.restrict A.support) := by
  intro G χ j A tag
  have hZU : (G.E true).chart.Z = (J.frame true).D.Z := (J.frame true).Z_eq
  have hZL : (G.E false).chart.Z = (J.frame false).D.Z := (J.frame false).Z_eq
  have hAU : (G.E true).chart.tip.im = par 1 := congrArg Complex.im (J.frame true).center
  have hAL : (G.E false).chart.tip.im = -(par 1) := congrArg Complex.im (J.frame false).center
  have hCU : Chart Q (G.E true).chart.tip
      (d10FrameMap par true (G.E true).chart.tip) (d10FrameDeriv par true (G.E true).chart.tip)
      (d10FrameSecond par true (G.E true).chart.tip) (G.E true).chart.Z (J.frame true).D.Z₁ 1 := by
    rw [hZU]
    exact (J.frame true).C
  have hCL : Chart Q (G.E false).chart.tip
      (d10FrameMap par false (G.E false).chart.tip) (d10FrameDeriv par false (G.E false).chart.tip)
      (d10FrameSecond par false (G.E false).chart.tip) (G.E false).chart.Z (J.frame false).D.Z₁ (-1) := by
    rw [hZL]
    exact (J.frame false).C
  obtain ⟨hLower,hUpper,_⟩ := d8ActualFixedWindow_axis_anchors_and_middle_band hCU hCL hAU hAL
  have hχL : ∀ t ∈ Icc Q.t₀ Q.t₁,
      graphPoint χ ((G.E false).chart.Z (-(t : ℂ))).im = (G.E false).chart.Z (-(t : ℂ)) := by
    simpa only [hZL] using (J.frame false).axisGraph
  have hχU : ∀ t ∈ Icc Q.t₀ Q.t₁,
      graphPoint χ ((G.E true).chart.Z (-(t : ℂ))).im = (G.E true).chart.Z (-(t : ℂ)) := by
    simpa only [hZU] using (J.frame true).axisGraph
  let Z := fun t => (G.E t).chart.Z
  let g := fun (bank tip : Bool) =>
    if tip then d10NativeUpperGraph Q Z (ε^8) χ bank else d10NativeLowerGraph Q Z (ε^8) χ bank
  have hLabel (side : Bool) :
      D8StoppedLipLabelCarriers (G.N side) (Z false) (Z true) (ε^8) Q.c₁ Q.C₁
        (J.stopL side) (J.stopU side) (endpointLensUpper false side) (endpointLensUpper true side)
        (d10NativeLowerGraph Q Z (ε^8) χ side) (d10NativeCenterGraph (ε^8) χ side)
        (d10NativeUpperGraph Q Z (ε^8) χ side)
        (d10NativeFixedStart Q Z false) (d10NativeFixedEnd Q Z false)
        (-d10NativeFixedEnd Q Z true) (-d10NativeFixedStart Q Z true) := by
    have HZ : Z = fun t => (J.frame t).D.Z := funext (fun t => (J.frame t).Z_eq)
    rw [HZ]
    exact J.labels side
  have hOrder := hCentralL.le.trans hCentralU.le
  cases splice with
  | none =>
    have hS' : ε^8 < S := by
      have hmul := mul_le_mul_of_nonneg_right (le_max_right (Q.c₁/Q.m) 1) hρ.1.le
      nlinarith only [hmul,hS,hρ.1]
    exact firstMode_native_central_raw_bank_memLp_whole_support G HS hu hh hd hρ.1 hS' hCross
      ha hb₂ hDegree c hI right child g J.stopL J.stopU
      (fun side => by
        first
        | exact hLabel side
        | simpa only [g,G,D10ActualNativeGeometry.contour,d10NativeCenterGraph,
            d10NativeFixedStart,d10NativeFixedEnd,d10NativeFixedEdge,Bool.false_eq_true,
            if_true,if_false,Bool.coe_false,Bool.coe_true] using hLabel side)
      hLower hUpper hOrder tag
  | some tip =>
    have hCross' : 0 < χ 0 := by linarith only [hCross,hρ.1]
    exact firstMode_native_fixed_splice_raw_bank_memLp_of_labels G hCU hCL hχL hχU
      HS hu hh hd hρ hR hS hCross' ha hb₂ hDegree c hI J.stopL J.stopU hLower hUpper hOrder
      (firstMode_fixed_splice_windows_exclude_real G hCentralL hCentralU)
      hLabel right tip child tag

end
end Nuttall.DeficitII
