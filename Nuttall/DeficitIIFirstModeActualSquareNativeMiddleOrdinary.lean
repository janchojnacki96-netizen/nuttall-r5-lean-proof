import Nuttall.DeficitIIFirstModeActualNativeMiddleOrdinaryFromSortedRow
import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Transport the exact ordinary middle banks to the actual edge functions consumed by the growing-square face assembly. -/
theorem firstMode_actual_square_native_middle_ordinary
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
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      ∀ y∈Ioo (Y band.castSucc) (Y band.succ),
        let w := cartPoint (Xedge y) y
        let Δ := firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ w
          (phaseWithRoot (par 0) u h R lam ε w (curvedRoot (par 0) (par 1) χ w))
        Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
        ∀ k : Fin 2,
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | z.re<Xedge z.im}] w) (𝓝 ((Raw tagW w).ofLp k)) ∧
          Tendsto (fun z => (H z).ofLp k)
            (𝓝[{z : ℂ | Xedge z.im<z.re}] w) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro G χ D src T rows ord hNative hLabel hX Xedge
  have hGap : Disjoint (Ioo (Y band.castSucc) (Y band.succ)) (Set.range Y) := by
    apply Set.disjoint_left.mpr
    rintro _ ht ⟨j,rfl⟩
    have hl := hSort.lt_iff_lt.mp ht.1
    have hr := hSort.lt_iff_lt.mp ht.2
    change band.val < j.val at hl
    change j.val < band.val+1 at hr
    omega
  have hEdge : Xedge = fun t => (rows (ord edge).1).X (ord edge).2 t := funext hX
  rw [hEdge]
  exact firstMode_actual_native_middle_ordinary_of_sorted_row
    (q:=q) (h:=h) (R:=R) (lam:=lam) J hDepth hρ c hTube hRad hCont HS hd hu hI
    right splice child hGap h0 hlo hhi rows ord edge (hLabel.symm.trans hNative)

end
end Nuttall.DeficitII
