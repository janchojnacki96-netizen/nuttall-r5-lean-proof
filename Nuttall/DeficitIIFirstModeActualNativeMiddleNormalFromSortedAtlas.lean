import Nuttall.DeficitIIFirstModeActualNativeMiddleRegularGuards
import Nuttall.DeficitIIFirstModeMiddleNormalFromSortedAtlas

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- The selected native augmented atlas gives the exact signed trace
on a regular middle or splice child of the literal realized stop.
All local chart and height-budget data are selected from that stop. -/
theorem firstMode_actual_native_middle_normal_from_sorted_atlas
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    (hDepth : Q.V*Q.S ≤ par 1) (hρ : ε^8 ∈ Ioc 0 Q.ρmax)
    {q p : ℕ} {u h R lam d Xr L η B₀ K S : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (hTube : (max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(par 1)) (par 1), ContinuousAt (supportCut par X) y)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B₀ K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) S) (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c))
    (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count)
    {lo hi s : ℝ}
    {levels : Set ℝ} {n : ℕ} :
    let G := J.contour
    let χ := supportCut par X
    let D := fun tip => (J.frame tip).D
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R src
    let y := (A.point s).im
    let T := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ (par 1) χ
    s∈Ioo 0 (G.R right (Sum.inr splice)).length →
    y∈Ioo lo hi →
    ∀ (rows : ∀ p : D8AugmentedHeightParent G.E G.N G.R, D8HeightBandArcRows (T p) lo hi)
      (ord : Fin n ≃ (Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count)),
      D8ActualNativeBandFragments A levels (rows (Sum.inl src)) →
      y ≠ 0 → y ≠ d8ActualStoppedLensSeam G.E Q false →
      y ≠ d8ActualStoppedLensSeam G.E Q true →
      let w := A.point s
      let orient := d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction) src.1
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
        (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
      Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s) orient v)).ofLp k)
          (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagW w).ofLp k)) ∧
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s) (-orient) v)).ofLp k)
          (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro G χ D src A y T hs hy rows ord frag h0 hlo hhi
  let Z := fun tip => (J.frame tip).D.Z
  let lL := d10NativeFixedStart Q Z false
  let rL := d10NativeFixedEnd Q Z false
  let lU := d10NativeFixedStart Q Z true
  let rU := d10NativeFixedEnd Q Z true
  let gL := d10NativeLowerGraph Q Z (ε^8) χ right
  let gU := d10NativeUpperGraph Q Z (ε^8) χ right
  let gc := d10NativeCenterGraph (ε^8) χ right
  have hA : (G.E true).chart.tip.im = par 1 := congrArg Complex.im (J.frame true).center
  have hB : (G.E false).chart.tip.im = -(par 1) := congrArg Complex.im (J.frame false).center
  have hZ (tip : Bool) : (G.E tip).chart.Z = Z tip := (J.frame tip).Z_eq
  have hGraph : d8LipMiddleAbscissa rL (-rU) gL gc gU =
      d8ActualStoppedLensMiddleAbscissa G.E G.Q (ε^8) χ right := by
    unfold d8ActualStoppedLensMiddleAbscissa
    rw [hZ false,hZ true]
    rfl
  have MD : D8LipMiddleData gL gc gU lL rL (-rU) (-lU) :=
    d8ActualFixedWindow_middleData (ρ:=ε^8) (J.frame true).C (J.frame false).C hA hB hDepth χ right
  have N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      (ε^8) G.Q.c₁ G.Q.C₁ (J.stopL right) (J.stopU right) (endpointLensUpper false right)
      (endpointLensUpper true right) gL gc gU lL rL (-rU) (-lU) := by
    rw [hZ false,hZ true]
    exact J.labels right
  let Rm := G.R right (Sum.inr splice)
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  have hsSupp : s∈A.support := hc.support.symm ▸ Ioo_subset_Icc_self hs
  have hz : A.point s∈A.closedSource := subset_closure ⟨s,hsSupp,rfl⟩
  obtain ⟨reg,rails,disks,tube⟩ :=
    firstMode_actual_native_middle_regular_guards J hDepth hρ hTube hRad hCont HS
      right splice child (A.point s) hz h0 hlo hhi
  exact firstMode_native_middle_normal_probes_from_sorted_atlas
    G (q:=q) (h:=h) (R:=R) (lam:=lam) right splice child (J.heights right splice) D c HS hd hu hI
    circle N MD hGraph hs hy rows ord frag reg rails disks tube

end
end Nuttall.DeficitII
