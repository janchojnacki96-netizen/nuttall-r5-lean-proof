import Nuttall.DeficitIIFirstModePhysicalSquareFrame

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Topology Interval BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- Package the already verified ordered physical atlas into square
frames for the local Cauchy producers. The marks are chosen before the pole. -/
theorem firstMode_actual_growing_square_frames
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
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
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
    ∀ (pole : ℂ), pole.im ∉ marks₀ →
    ∀ᶠ T : ℝ in atTop,
      Nonempty (FirstModePhysicalSquareFrame J.contour D Q.C₁ b χ marks₀ pole T) := by
  intro E M R D b χ Native Par C A
  obtain ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,hTail⟩ :=
    firstMode_actual_growing_atlas_at_unmarked_pole
      S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge
      hDepth hb hMargin hR hS hCut hCurv hEnds χ₁ χ₂ hχ hχC
  refine ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,?_⟩
  intro pole hPole
  filter_upwards [hTail pole hPole] with T ht
  obtain ⟨hPos,hIm,hRe,Y,hBot,hTop,hY,hRange,hPoleY,hZero,hHits,band,hBand,rows,P,ord,
    hLabel,hCoord,lb,ub,inv,hFrag,hTrim,hRegular,hCover⟩ := ht
  exact ⟨{
    Y := Y
    pos := hPos
    poleIm := hIm
    poleRe := hRe
    bot := hBot
    top := hTop
    sorted := hY
    range_eq := hRange
    poleY := hPoleY
    zeroY := hZero
    band := band
    band_eq := hBand
    rows := rows
    P := P
    ord := ord
    label_eq := hLabel
    coord_eq := hCoord
    lb := lb
    ub := ub
    inv := inv
    hit_finite := hHits
    fragment := hFrag
    trim := hTrim
    regular := hRegular
    nativeCover := fun circle kind Hminus Δ k => hCover circle kind Hminus Δ pole k }⟩

end
end Nuttall.DeficitII
