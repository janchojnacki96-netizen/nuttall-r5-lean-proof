import Nuttall.DeficitIIFirstModeSquareRowsAndEdgeFragments
import Nuttall.DeficitIIFirstModeActualSignedNativeHeightFibres
import Nuttall.DeficitID10ActualFixedSquareHeightCalendar

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- For every sufficiently large physical square, choose the actual ordered
atlas around an unmarked pole. The physical geometry, native fragments and
finite source pullbacks are retained on the same atlas. -/
theorem firstMode_actual_growing_atlas_at_unmarked_pole
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax Q))
    (hBandρ : ρ ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1)))))
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁)
    (hDepth : Q.V*Q.S≤p 1) (hb : 0 < p 1)
    (hMargin : ρ<Q.my*Q.S) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hCut : Q.C₁*ρ<Q.S) (hCurv : Q.K*(2*ρ)<(1/2:ℝ)/Q.V)
    (hEnds : supportCut p X (-(p 1))=p 0 ∧ supportCut p X (p 1)=p 0)
    (χ₁ χ₂ : ℝ → ℝ)
    (hχ : ∀ y∈Ioo (-(p 1)) (p 1),
      HasDerivAt (supportCut p X) (χ₁ y) y ∧ HasDerivAt χ₁ (χ₂ y) y)
    (hχC : ContinuousOn (supportCut p X) (Icc (-(p 1)) (p 1))) :
    let E := J.contour.E
    let M := J.contour.N
    let R := J.contour.R
    let D := fun tip => (J.frame tip).D
    let b := p 1
    let χ := supportCut p X
    let Native := D8StoppedArcIndex E M R
    let Par := D8AugmentedHeightParent E M R
    let C := d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ
    let carrier := ⋃ p : Par, C p
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    ∃ marks₀ : Finset ℝ, 0 ∈ marks₀ ∧
      (∀ tip, d8ActualStoppedLensSeam E Q tip ∈ (marks₀ : Set ℝ)) ∧
      (-b ∈ marks₀ ∧ b ∈ marks₀) ∧
      (∀ tip, ((E tip).outRay 0).im ∈ marks₀) ∧
      (∀ tip, (E tip).chart.tip.im-(E tip).ρ ∈ marks₀ ∧
        (E tip).chart.tip.im+(E tip).ρ ∈ marks₀) ∧
      (∀ j₁ j₂ : Par, j₁ ≠ j₂ → ∀ z ∈ C j₁ ∩ C j₂, z.im ∈ marks₀) ∧
      (∀ j z, z ∈ (A j).closedSource → z ∈ curvedCut b χ → z.im ∈ marks₀) ∧
      (∀ j (tip : Bool) (k : Option Bool) z, z ∈ (A j).closedSource →
        z ∈ d8InternalAiryUnitAxis (D tip)
          (actualInternalAiryDirection (actualAuxAiryDirection k)) Q.C₁ (E tip).ρ →
        z.im ∈ marks₀) ∧
      (∀ j : Native, ((A j).point 0).im ∈ marks₀ ∧
        ((A j).point (d8StoppedNativeHeightEndpoint E M R j)).im ∈ marks₀) ∧
      (actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁
        (fun tip bank => if tip then J.stopU bank else J.stopL bank)) ⊆ (marks₀ : Set ℝ) ∧
    ∀ (z : ℂ), z.im ∉ marks₀ →
    ∀ᶠ T : ℝ in atTop,
    0 < T ∧ (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
    ∃ Y : Fin (marks₀.card+2) → ℝ,
      Y 0 = -T ∧ Y (Fin.last (marks₀.card+1)) = T ∧ StrictMono Y ∧
      Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) ∧
      z.im ∉ Set.range Y ∧ (0:ℝ) ∈ Set.range Y ∧
      (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
    let marks := insert (-T) (insert T marks₀)
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∃ band : Fin (marks₀.card+1) ≃ B, (∀ i, (band i).1=(Y i.castSucc,Y i.succ)) ∧
    ∃ rows : ∀ e : B, ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2,
    ∃ P : D8StoppedSquareBandCoordinates E M R (n:=marks₀.card) Y T carrier,
    ∃ ord : ∀ i, Fin (P.m i) ≃ Sigma (fun p : Par => Fin (rows (band i) p).count),
      (∀ i e, P.label i e=(ord i e).1) ∧
      (∀ i e t,
        P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t) ∧
    ∃ lb ub : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ,
    ∃ inv : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ → ℝ,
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
          inv i e t ∈ (A j).support ∧ (A j).point (inv i e t) ∉ curvedCut b χ)) ∧
      (∀ δ i e j, P.label i e = Sum.inl j →
        P.start δ i e = min (inv i e (Y i.castSucc+δ)) (inv i e (Y i.succ-δ)) ∧
        P.stop δ i e = max (inv i e (Y i.castSucc+δ)) (inv i e (Y i.succ-δ))) ∧
      (∀ i : Fin (marks₀.card+1), ∀ t ∈ Ioo (Y i.castSucc) (Y i.succ), t ∉ (marks₀ : Set ℝ)) ∧
      ∀ (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
        (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
        (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2),
        let G := fun j s =>
          (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
            ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
        (∀ j, IntegrableOn (G j) (A j).support volume) →
        D8StoppedSquareBandNativeCover (n:=marks₀.card) P circle kind Hminus Δ pole k := by
  intro E M R D b χ Native Par C carrier A y
  obtain ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,hTail⟩ :=
    firstMode_actual_native_growing_squares_with_rows_and_edge_fragments
      S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge
      hDepth hb hMargin hR hS hCut hCurv hEnds χ₁ χ₂ hχ hχC
  refine ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,?_⟩
  intro z hz
  filter_upwards [actual_growing_square_height_calendar_of_marks marks z hz,hTail] with T ht hT
  obtain ⟨hPos,hIm,hRe,Y,hBot,hTop,hY,hRange,hGap,hPole⟩ := ht
  have hZero : (0:ℝ) ∈ Set.range Y := by
    rw [hRange]
    exact Or.inr h0
  have hF : (Set.range Y).Finite := Set.finite_range Y
  have hHit : ∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite :=
    firstMode_actual_native_finite_height_of_signed_saddle S J U L he heSmall hbudget hTip
      hsu hsl hrl hU hL hρ.1 hSmall hdlo hdhi hF
  exact ⟨hPos,hIm,hRe,Y,hBot,hTop,hY,hRange,hPole,hZero,hHit,hT Y hBot hTop hY hRange⟩

end
end Nuttall.DeficitII
