import Nuttall.DeficitIIFirstModeActualSquareNativeMiddleOrdinary
import Nuttall.DeficitIIFirstModePhysicalSquareFrame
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
theorem firstMode_physical_square_frame_middle_ordinary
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
    (marks : Finset ℝ) (pole : ℂ) (T : ℝ)
    (F : FirstModePhysicalSquareFrame J.contour (fun tip => (J.frame tip).D)
      Q.C₁ (par 1) (supportCut par X) marks pole T)
    (hSeam : ∀ tip, d8ActualStoppedLensSeam J.contour.E Q tip ∈ marks) :
    let G := J.contour
    let P := F.P
    let Y := F.Y
    let ell := upperVerticalGConstant (par 0) u h R lam ε
    let H := firstModeStoppedH G q p (par 0) (par 1) u h R lam d ε (ε^8) (supportCut par X) c ell
    ∀ i e j, P.label i e = Sum.inl j → ∀ right splice,
      j.1 = Sum.inr (right,Sum.inr splice) →
      ∀ y ∈ Ioo (Y i.castSucc) (Y i.succ), ∀ k : Fin 2, ∃ west east : ℂ,
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | z.re < P.X i e.castSucc.succ z.im}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 west) ∧
        Tendsto (fun z => (H z).ofLp k)
          (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im < z.re}]
            (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 east) := by
  intro G P Y ell H i e j hLabel right splice hParent y hy k
  rcases j with ⟨parent,child⟩
  change parent = Sum.inr (right,Sum.inr splice) at hParent
  subst parent
  let C := d8AugmentedHeightParentCarrier G.E G.N G.R (fun tip => (J.frame tip).D)
    Q.C₁ (par 1) (supportCut par X)
  have hlo : (F.band i).1.1 = Y i.castSucc := congrArg Prod.fst (F.band_eq i)
  have hhi : (F.band i).1.2 = Y i.succ := congrArg Prod.snd (F.band_eq i)
  obtain ⟨rows,ord,hOrd,hCoord⟩ :=
    firstMode_square_rows_reindex_exact_heights C hlo hhi (P.label i)
      (fun e => P.X i e.castSucc.succ) (fun e => P.X₁ i e.castSucc.succ)
      (fun e => P.X₂ i e.castSucc.succ) (F.rows (F.band i)) (F.ord i) (F.label_eq i) (F.coord_eq i)
  have hs (tip : Bool) : d8ActualStoppedLensSeam G.E Q tip ∈ Set.range Y := by
    rw [F.range_eq]
    exact Or.inr (hSeam tip)
  have hr := firstMode_actual_square_native_middle_ordinary (h:=h) (R:=R) (lam:=lam)
    J hDepth hρ c hTube hRad hCont HS hd hu hI right splice child P i e F.sorted F.zeroY
    (hs false) (hs true) rows ord hLabel (hOrd e) (fun t => (hCoord e t).1) y hy
  exact ⟨_,_,hr.2 k⟩

end
end Nuttall.DeficitII
