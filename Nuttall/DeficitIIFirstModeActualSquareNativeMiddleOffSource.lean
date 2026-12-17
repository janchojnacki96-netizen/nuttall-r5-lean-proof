import Nuttall.DeficitIIFirstModeActualNativeMiddleOrdinaryFromSortedRow
import Nuttall.DeficitIIFirstModeNativeMiddleFlux

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- An exact middle square edge is off the old source and lies in the actual log domain at every height of its regular band. -/
theorem firstMode_actual_square_native_middle_off_source
    {Q : Scales} {dlo dhi X R₀ speed count ε : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    (hDepth : Q.V*Q.S ≤ par 1) (hρ : ε^8 ∈ Ioc 0 Q.ρmax)
    {d Xr L η B₀ K S : ℝ} {W : Set ℂ}
    (hTube : (max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(par 1)) (par 1), ContinuousAt (supportCut par X) y)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B₀ K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) S) (firstModeLogDomain d) W)
    (right : Bool) (splice : Option Bool)
    (child : Fin (J.contour.R right (Sum.inr splice)).cells.count)
    {n : ℕ} {Y : Fin (n+2) → ℝ} {T₀ : ℝ} {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates J.contour.E J.contour.N J.contour.R Y T₀ carrier)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hSort : StrictMono Y)
    (h0 : (0:ℝ)∈Set.range Y)
    (hlo : d8ActualStoppedLensSeam J.contour.E Q false∈Set.range Y)
    (hhi : d8ActualStoppedLensSeam J.contour.E Q true∈Set.range Y) :
    let G := J.contour
    let χ := supportCut par X
    let D := fun tip => (J.frame tip).D
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let T := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ (par 1) χ
    ∀ (rows : ∀ p : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (T p) (Y band.castSucc) (Y band.succ))
      (ord : Fin (P.m band) ≃ (Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count)),
      P.label band edge = Sum.inl src →
      P.label band edge = (ord edge).1 →
      (∀ t, P.X band edge.castSucc.succ t = (rows (ord edge).1).X (ord edge).2 t) →
      let Xedge := P.X band edge.castSucc.succ
      ∀ y∈Ioo (Y band.castSucc) (Y band.succ),
        let w := cartPoint (Xedge y) y
        w∉Set.range (physicalMomentPoint (par 0) (par 1) χ) ∧
        w.im≠0 ∧ w∈firstModeLogDomain d := by
  intro G χ D src T rows ord hNative hLabel hX Xedge y hy w
  have hGap : Disjoint (Ioo (Y band.castSucc) (Y band.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hl := hSort.lt_iff_lt.mp ht.1
    have hr := hSort.lt_iff_lt.mp ht.2
    change band.val < j.val at hl
    change j.val < band.val+1 at hr
    omega
  have hLabel' : (ord edge).1 = Sum.inl src := hLabel.symm.trans hNative
  have hw : w∈(d10StoppedSource G.E G.N G.R src).closedSource := by
    have hPoint := (rows (ord edge).1).point (ord edge).2 y hy
    apply (congrArg (fun j => w∈T j) hLabel').mp
    change cartPoint (P.X band edge.castSucc.succ y) y∈T ((ord edge).1)
    rw [hX y]
    exact hPoint
  have hwIm : w.im=y := cartPoint_im _ _
  have hNe (x : ℝ) (hx : x∈Set.range Y) : w.im≠x := by
    rw [hwIm]
    intro he
    exact Set.disjoint_left.mp hGap hy (he.symm ▸ hx)
  obtain ⟨reg,rails,disks,tube⟩ :=
    firstMode_actual_native_middle_regular_guards J hDepth hρ hTube hRad hCont HS
      right splice child w hw (hNe _ h0) (hNe _ hlo) (hNe _ hhi)
  obtain ⟨_,hPoint⟩ :=
    firstMode_actual_native_middle_point_on_selector_rail J hDepth right splice child w hw
  have hRe : w.re = d8ActualStoppedLensMiddleAbscissa G.E Q (ε^8) χ right w.im :=
    (congrArg Complex.re hPoint).trans (cartPoint_re _ _)
  have hSep : w.re≠χ w.im := by
    rw [hRe]
    cases right
    · exact rails.2.2.1.ne
    · exact rails.2.2.2.ne.symm
  refine ⟨?_,reg.2.1,HS.tube_subset tube⟩
  rintro ⟨s,hs⟩
  have hsy : s=w.im := by simpa only [physicalMomentPoint_im] using congrArg Complex.im hs
  subst s
  have he := congrArg Complex.re hs
  rw [physicalMomentPoint,if_pos reg.1,cartPoint_re] at he
  exact hSep he.symm

end
end Nuttall.DeficitII
