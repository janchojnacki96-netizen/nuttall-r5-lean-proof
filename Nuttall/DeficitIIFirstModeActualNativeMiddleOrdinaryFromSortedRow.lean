import Nuttall.DeficitIIFirstModeActualNativeMiddleNormalFromSortedAtlas
import Nuttall.DeficitIIFirstModeNativeMiddleRowBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Ordinary graph-side traces of a selected middle/splice edge on the exact native square-band carrier, with the three excluded heights recorded in the same calendar. -/
theorem firstMode_actual_native_middle_ordinary_of_sorted_row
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
    {lo hi : ℝ} {n : ℕ} {levels : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) levels)
    (h0 : (0:ℝ)∈levels)
    (hlo : d8ActualStoppedLensSeam J.contour.E Q false∈levels)
    (hhi : d8ActualStoppedLensSeam J.contour.E Q true∈levels) :
    let G := J.contour
    let χ := supportCut par X
    let D := fun tip => (J.frame tip).D
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R src
    let T := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ (par 1) χ
    ∀ (rows : ∀ p : D8AugmentedHeightParent G.E G.N G.R, D8HeightBandArcRows (T p) lo hi)
      (ord : Fin n ≃ (Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count))
      (i : Fin n), (ord i).1 = Sum.inl src →
      let Xedge := fun t => (rows (ord i).1).X (ord i).2 t
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      ∀ y∈Ioo lo hi,
        let w := cartPoint (Xedge y) y
        let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
        Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
        ∀ k : Fin 2,
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | z.re<Xedge z.im}] w) (𝓝 ((Raw tagW w).ofLp k)) ∧
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | Xedge z.im<z.re}] w) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro G χ D src A T rows ord i hlabel Xedge ell H Raw tagW tagE y hy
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
  let w := cartPoint (Xedge y) y
  have hw : w∈A.closedSource := by
    have hh := (rows (ord i).1).point (ord i).2 y hy
    exact (congrArg (fun j => w∈T j) hlabel).mp hh
  have hY (a : ℝ) (ha : a∈levels) : w.im ≠ a := by
    rw [show w.im = y from cartPoint_im _ _]
    intro he
    exact Set.disjoint_left.mp hGap hy (he.symm ▸ ha)
  obtain ⟨reg,rails,disks,tube⟩ :=
    firstMode_actual_native_middle_regular_guards J hDepth hρ hTube hRad hCont HS
      right splice child w hw (hY _ h0) (hY _ hlo) (hY _ hhi)
  let Aedge : Fin 3 → ℝ → ℝ := fun _ => Xedge
  let lab : Fin 1 → D8AugmentedHeightParent G.E G.N G.R := fun _ => Sum.inl src
  have hRow (t : ℝ) (ht : t∈Ioo lo hi) :
      cartPoint (Aedge (0 : Fin 1).castSucc.succ t) t∈T (lab 0) := by
    have hh := (rows (ord i).1).point (ord i).2 t ht
    exact (congrArg (fun j => cartPoint (Xedge t) t∈T j) hlabel).mp hh
  have hwy : w.im = y := cartPoint_im _ _
  rw [hwy] at reg rails
  exact firstMode_native_middle_band_row_banks (h:=h) (R:=R) (lam:=lam)
    G D c HS hd hu hI src right splice rfl N MD hGraph Aedge lab 0 rfl
    hy.1 hy.2 hRow
    (fun t ht => by have he : t=y := le_antisymm ht.2 ht.1; subst t; exact reg)
    (fun t ht => by have he : t=y := le_antisymm ht.2 ht.1; subst t; exact rails)
    (fun t ht => by have he : t=y := le_antisymm ht.2 ht.1; subst t; exact disks)
    (fun t ht => by have he : t=y := le_antisymm ht.2 ht.1; subst t; exact tube)
    y ⟨le_rfl, le_rfl⟩

end
end Nuttall.DeficitII
