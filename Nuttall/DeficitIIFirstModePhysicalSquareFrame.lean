import Nuttall.DeficitIIFirstModeActualGrowingAtlasAtUnmarkedPole

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Topology Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- A physical square keeps its original native and auxiliary rows,
the single order permutation, and the original source parameters.
Only geometry is retained here; no boundary limits or representation. -/
structure FirstModePhysicalSquareFrame
    (G : D10ActualStoppedContour)
    {F : Bool → ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (F tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ) (marks₀ : Finset ℝ) (pole : ℂ) (T : ℝ) where
  Y : Fin (marks₀.card+2) → ℝ
  pos : 0 < T
  poleIm : -T < pole.im ∧ pole.im < T
  poleRe : -T < pole.re ∧ pole.re < T
  bot : Y 0 = -T
  top : Y (Fin.last (marks₀.card+1)) = T
  sorted : StrictMono Y
  range_eq : Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ)
  poleY : pole.im ∉ Set.range Y
  zeroY : (0:ℝ) ∈ Set.range Y
  band : Fin (marks₀.card+1) ≃
    (d8ActualTrimmedSquareHeightGaps (insert (-T) (insert T marks₀)) (-T) T : Set (ℝ×ℝ))
  band_eq : ∀ i, (band i).1 = (Y i.castSucc,Y i.succ)
  rows : ∀ e :
    (d8ActualTrimmedSquareHeightGaps (insert (-T) (insert T marks₀)) (-T) T : Set (ℝ×ℝ)),
    ∀ j : D8AugmentedHeightParent G.E G.N G.R,
    D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D C₁ b χ j) e.1.1 e.1.2
  P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
    (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D C₁ b χ j)
  ord : ∀ i, Fin (P.m i) ≃ Sigma (fun p => Fin (rows (band i) p).count)
  label_eq : ∀ i e, P.label i e=(ord i e).1
  coord_eq : ∀ i e t,
    P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
    P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
    P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t
  lb : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ
  ub : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ
  inv : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ → ℝ
  hit_finite :
    let A := d10StoppedSource G.E G.N G.R
    ∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' Set.range Y).Finite
  fragment :
    let A := d10StoppedSource G.E G.N G.R
    let y := fun j s => ((A j).point s).im
      (∀ i e j, P.label i e = Sum.inl j →
        (StrictMonoOn (y j) (Icc (lb i e) (ub i e)) ∨ StrictAntiOn (y j) (Icc (lb i e) (ub i e))) ∧
        (∀ s ∈ Ioo (lb i e) (ub i e), HasDerivAt (A j).point ((A j).tangent s) s) ∧
        ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (lb i e) (ub i e)) ∧
        (∀ t ∈ Ioo (Y i.castSucc) (Y i.succ),
          inv i e t ∈ Ioo (lb i e) (ub i e) ∧ y j (inv i e t) = t ∧
          (A j).point (inv i e t) = cartPoint (P.X i e.castSucc.succ t) t ∧
          P.X₁ i e.castSucc.succ t = ((A j).tangent (inv i e t)).re/((A j).tangent (inv i e t)).im ∧
          ((A j).tangent (inv i e t)).im ≠ 0) ∧
        (∀ t ∈ Ioo (Y i.castSucc) (Y i.succ),
          inv i e t ∈ (A j).support ∧ (A j).point (inv i e t) ∉ curvedCut b χ))
  trim :
      (∀ δ i e j, P.label i e = Sum.inl j →
        P.start δ i e = min (inv i e (Y i.castSucc+δ)) (inv i e (Y i.succ-δ)) ∧
        P.stop δ i e = max (inv i e (Y i.castSucc+δ)) (inv i e (Y i.succ-δ)))
  regular :
      (∀ i : Fin (marks₀.card+1), ∀ t ∈ Ioo (Y i.castSucc) (Y i.succ), t ∉ (marks₀ : Set ℝ))
  nativeCover : ∀ (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex G.E G.N G.R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex G.E G.N G.R → ℝ → D8JumpMatrix) (k : Fin 2),
    let A := d10StoppedSource G.E G.N G.R
    let g := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    (∀ j, IntegrableOn (g j) (A j).support volume) →
      D8StoppedSquareBandNativeCover P circle kind Hminus Δ pole k

end
end Nuttall.DeficitII
