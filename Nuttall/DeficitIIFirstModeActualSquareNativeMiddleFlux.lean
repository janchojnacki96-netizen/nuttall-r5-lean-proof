import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleOrdinary
import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleOffSource

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Exact signed middle edge flux in a trimmed square band, in the same normalization as the native Cauchy integral. -/
theorem firstMode_actual_square_native_middle_flux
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
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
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
      ∀ (inv : ℝ → ℝ) {l r α β : ℝ},
      Y band.castSucc < α → α < β → β < Y band.succ → l < r →
      let A := d10StoppedSource G.E G.N G.R src
      Ioo l r⊆A.support →
      (∀ s∈Ioo l r, HasDerivAt A.point (A.tangent s) s) →
      ContinuousOn (fun s => (A.tangent s).im) (Ioo l r) →
      (∀ y∈Ioo (Y band.castSucc) (Y band.succ),
        inv y∈Ioo l r ∧ (A.point (inv y)).im=y ∧
        A.point (inv y)=cartPoint (Xedge y) y ∧
        P.X₁ band edge.castSucc.succ y=(A.tangent (inv y)).re/(A.tangent (inv y)).im ∧
        (A.tangent (inv y)).im≠0) →
      ∀ (pole : ℂ) (k : Fin 2), (∀ y∈Icc α β, cartPoint (Xedge y) y≠pole) →
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := fun z => (firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell z).ofLp k
      let F := fun j : Fin (P.m band+1) => extendFrom (physicalHorizontalStripFace (P.X band) α β j) H
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagE := if right then none else some true
      let Δ := fun s => firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ (A.point s)
        (phaseWithRoot (par 0) u h R lam ε (A.point s) (curvedRoot (par 0) (par 1) χ (A.point s)))
      let orient := d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction) src.1
      cauchyArcCauchyScale 1 *
        (graphUpward (fun z => F edge.castSucc z/(z-pole)) α β Xedge (P.X₁ band edge.castSucc.succ) -
         graphUpward (fun z => F edge.succ z/(z-pole)) α β
            (P.X band edge.succ.castSucc) (P.X₁ band edge.succ.castSucc)) =
      ∫ s in min (inv α) (inv β)..max (inv α) (inv β),
        cauchyArcCauchyScale (orient:ℂ) * (A.tangent s/(A.point s-pole)) *
          (d8RowMul (Raw tagE (A.point s)) (Δ s)).ofLp k := by
  intro G χ D src T rows ord hNative hLabel hX Xedge inv l r α β hα hαβ hβ hLR
    A hSupp hDeriv hVel hInv pole k hMiss
  have hWithin : Icc α β ⊆ Ioo (Y band.castSucc) (Y band.succ) :=
    fun _ hy => ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hXC (e) : ContinuousOn (P.X band e) (Icc α β) := by
    intro y hy
    exact (P.jets band e y (hWithin hy)).1.continuousAt.continuousWithinAt
  have hOrd (y : ℝ) (hy : y∈Icc α β) : StrictMono (fun e => P.X band e y) :=
    P.strict band y (hWithin hy)
  have hX₁ : ContinuousOn (P.X₁ band edge.castSucc.succ) (Icc α β) := by
    intro y hy
    exact (P.jets band edge.castSucc.succ y (hWithin hy)).2.continuousAt.continuousWithinAt
  have hLocal := firstMode_actual_square_native_middle_off_source J hDepth hρ hTube hRad hCont HS
    right splice child P band edge hSort h0 hlo hhi rows ord hNative hLabel hX
  have hBank := firstMode_actual_square_native_middle_ordinary
    (q:=q) (h:=h) (R:=R) (lam:=lam) J hDepth hρ c hTube hRad hCont HS hd hu hI
    right splice child P band edge hSort h0 hlo hhi rows ord hNative hLabel hX
  exact firstMode_native_middle_band_flux (q:=q) (h:=h) (R:=R) (lam:=lam)
    G c k HS hd hu hI right splice child (J.heights right splice) circle hCircle
    (P.X band) (P.X₁ band) (P.label band) edge inv hα hαβ hβ hLR hXC hOrd pole
    hNative hSupp hDeriv hVel hInv hX₁ hMiss (fun y hy => hLocal y (hWithin hy))
    (fun y hy => (hBank y (hWithin hy)).2 k)

end
end Nuttall.DeficitII
