import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleOrdinary
import Nuttall.DeficitIIFirstModeSquareRowsExactHeights

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Transport the exact ordinary middle banks to the actual edge functions consumed by the growing-square face assembly. -/
theorem firstMode_actual_square_native_middle_ordinary_callback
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
    let C := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ (par 1) χ
    ∀ (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands),
      (∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ)) →
      ∀ (rows : ∀ B : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
        D8HeightBandArcRows (C j) B.1.1 B.1.2)
        (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count)),
      (∀ i e, P.label i e = (ord i e).1) →
      (∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X₂ (ord i e).2 t) →
      P.label band edge = Sum.inl src →
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      ∀ y∈Ioo (Y band.castSucc) (Y band.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X band edge.castSucc.succ z.im}]
            (cartPoint (P.X band edge.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X band edge.castSucc.succ z.im < z.re}]
            (cartPoint (P.X band edge.castSucc.succ y) y)) (𝓝 east) := by
  intro G χ D src C bands bandOf hbnd rows ord hLabel hX hs ell H y hy k
  obtain ⟨rows',ord',hLabel',hX'⟩ :=
    firstMode_square_rows_reindex_exact_heights C
      (congrArg Prod.fst (hbnd band)) (congrArg Prod.snd (hbnd band))
      (P.label band) (fun e => P.X band e.castSucc.succ)
      (fun e => P.X₁ band e.castSucc.succ) (fun e => P.X₂ band e.castSucc.succ)
      (rows (bandOf band)) (ord band) (hLabel band) (hX band)
  have h := firstMode_actual_square_native_middle_ordinary
    (q:=q) (h:=h) (R:=R) (lam:=lam) J hDepth hρ c hTube hRad hCont HS hd hu hI
    right splice child P band edge hSort h0 hlo hhi
    rows' ord' hs (hLabel' edge) (fun t => (hX' edge t).1) y hy
  exact ⟨_,_,h.2 k⟩

end
end Nuttall.DeficitII
