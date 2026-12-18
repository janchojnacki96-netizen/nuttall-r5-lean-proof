import Nuttall.DeficitIIFirstModeActualGrowingAtlasAtUnmarkedPole
import Nuttall.DeficitIIFirstModeGrowingSquaresOfWholeBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Interval BigOperators Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

/-- Exhaust using the actual sorted atlas. Boundary callbacks receive its
actual marked heights, original parameter, labels and inverse; no caller
has to provide a global Cauchy representation, full square receipts,
finite pullbacks or native integral cover. -/
theorem firstMode_hRep_of_actual_signed_atlas_and_local_edges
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
    (hχC : ContinuousOn (supportCut p X) (Icc (-(p 1)) (p 1)))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (hCircle : ∀ t, circle t=1 ∨ circle t= -1)
    (HH : ℂ → D8Row)
    (Hminus Hplus : D8StoppedArcIndex J.contour.E J.contour.N J.contour.R → ℝ→D8Row)
    (Δ : D8StoppedArcIndex J.contour.E J.contour.N J.contour.R → ℝ→D8JumpMatrix)
    {δJump : ℝ} :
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
    ∃ marks₀ : Finset ℝ, (0:ℝ) ∈ marks₀ ∧
    ∀ (pole : ℂ) (k : Fin 2), pole.im ∉ marks₀ →
    let kind := fun (_ : Bool) => d8StoppedLipParent_direction
    let H := fun z => (HH z).ofLp k
    let W := fun w => H w/(w-pole)
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) +
       (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) +
       (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    pole∉carrier →
    Tendsto outer atTop (𝓝 0) →
    (∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    (∀ w, w.im ≠ 0 → w∉carrier → AnalyticAt ℂ H w) →
    (∀ j, FirstModeNativeSequenceBankPair J.contour circle kind κ HH j (Δ j) (Hplus j) (Hminus j)) →
    (∀ j, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A j).support, ‖Δ j s‖ ≤ δJump) →
    (∀ j, AEStronglyMeasurable (Δ j) ((volume : Measure ℝ).restrict (A j).support)) →
    (
      (∀ tip, d8ActualStoppedLensSeam E Q tip ∈ (marks₀ : Set ℝ)) →
      (-b ∈ marks₀ ∧ b ∈ marks₀) →
      (∀ tip, ((E tip).outRay 0).im ∈ marks₀) →
      (∀ tip, (E tip).chart.tip.im-(E tip).ρ ∈ marks₀ ∧
        (E tip).chart.tip.im+(E tip).ρ ∈ marks₀) →
      (∀ j₁ j₂ : Par, j₁ ≠ j₂ → ∀ z ∈ C j₁ ∩ C j₂, z.im ∈ marks₀) →
      (∀ j z, z ∈ (A j).closedSource → z ∈ curvedCut b χ → z.im ∈ marks₀) →
      (∀ j (tip : Bool) (k : Option Bool) z, z ∈ (A j).closedSource →
        z ∈ d8InternalAiryUnitAxis (D tip)
          (actualInternalAiryDirection (actualAuxAiryDirection k)) Q.C₁ (E tip).ρ →
        z.im ∈ marks₀) →
      (∀ j : Native, ((A j).point 0).im ∈ marks₀ ∧
        ((A j).point (d8StoppedNativeHeightEndpoint E M R j)).im ∈ marks₀) →
      (actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁
        (fun tip bank => if tip then J.stopU bank else J.stopL bank)) ⊆ (marks₀ : Set ℝ) →
    ∀ (T : ℝ), 0 < T → (-T < pole.im ∧ pole.im < T) → (-T < pole.re ∧ pole.re < T) →
    ∀ (Y : Fin (marks₀.card+2) → ℝ), Y 0 = -T → Y (Fin.last (marks₀.card+1)) = T →
      StrictMono Y → Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) →
      pole.im ∉ Set.range Y → (0:ℝ) ∈ Set.range Y →
    let marks := insert (-T) (insert T marks₀)
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∀ (band : Fin (marks₀.card+1) ≃ B) (hBand : ∀ i, (band i).1=(Y i.castSucc,Y i.succ))
    (rows : ∀ e : B, ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2)
    (P : D8StoppedSquareBandCoordinates E M R (n:=marks₀.card) Y T carrier)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun p : Par => Fin (rows (band i) p).count)),
      (∀ i e, P.label i e=(ord i e).1) →
      (∀ i e t,
        P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t) →
    ∀ (lb ub : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ),
    (inv : ∀ i : Fin (marks₀.card+1), Fin (P.m i) → ℝ → ℝ),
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
          inv i e t ∈ (A j).support ∧ (A j).point (inv i e t) ∉ curvedCut b χ)) →
      (∀ δ i e j, P.label i e = Sum.inl j →
        P.start δ i e = min (inv i e (Y i.castSucc+δ)) (inv i e (Y i.succ-δ)) ∧
        P.stop δ i e = max (inv i e (Y i.castSucc+δ)) (inv i e (Y i.succ-δ))) →
      (∀ i : Fin (marks₀.card+1), ∀ t ∈ Ioo (Y i.castSucc) (Y i.succ), t ∉ (marks₀ : Set ℝ)) →
    let lo := fun i : Fin (marks₀.card+1) => Y i.castSucc
    let hi := fun i : Fin (marks₀.card+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (marks₀.card+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (marks₀.card+1)) => hi i-δ
    let cap := fun t => graphHorizontal W t (-T) T
    (∀ i e j, P.label i e=Sum.inl j → ∀ y∈Ioo (lo i) (hi i), ∀ t : Fin 2, ∃ w v : ℂ,
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v)) ∧
    (∀ i e j, P.label i e=Sum.inr j → ∀ y∈Ioo (lo i) (hi i), ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v)) ∧
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, ∀ t ∈ ({α δ i,β δ i} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T) ∧
    (∀ i : Fin (marks₀.card+1), Tendsto (fun δ : ℝ => cap (α δ i))
      (𝓝[>] (0:ℝ)) (𝓝 (cap (lo i)))) ∧
    (∀ i : Fin (marks₀.card+1), Tendsto (fun δ : ℝ => cap (β δ i))
      (𝓝[>] (0:ℝ)) (𝓝 (cap (hi i)))) ) →
    H pole = ∑ j, ∫ s in (A j).support, G j s := by
  intro E M R D b χ Native Par C carrier A y
  obtain ⟨marks,h0,hSeam,hEdges,hRay,hCircleY,hContact,hOld,hAxis,hEnd,hProfile,hTail⟩ :=
    firstMode_actual_growing_atlas_at_unmarked_pole
      S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge
      hDepth hb hMargin hR hS hCut hCurv hEnds χ₁ χ₂ hχ hχC
  refine ⟨marks,h0,?_⟩
  intro pole k hPoleUnmarked kind H W G outer hPole hOuter hWall hAnal hBanks hBound hMeas hLocal
  apply firstMode_hRep_of_growing_squares_with_whole_banks κ hκ HH J.contour b Q.C₁ χ D
    circle kind hCircle Hminus Hplus Δ pole k hPole hOuter hBanks hBound hMeas
  filter_upwards [hTail pole hPoleUnmarked,hWall] with T hT hWT
  obtain ⟨hPos,hIm,hRe,Y,hBot,hTop,hY,hRange,hPoleY,hZero,hHits,band,hBand,rows,P,ord,
    hLabel,hCoord,lb,ub,inv,hFrag,hTrim,hRegular,hCover⟩ := hT
  obtain ⟨hn,ha,hCap,hLo,hHi⟩ :=
    hLocal hSeam hEdges hRay hCircleY hContact hOld hAxis hEnd hProfile
      T hPos hIm hRe Y hBot hTop hY hRange hPoleY hZero band hBand rows P ord hLabel
      hCoord lb ub inv hFrag hTrim hRegular
  have hAn (i : Fin (marks.card+1)) (w : ℂ) (hw : w.im∈Ioo (Y i.castSucc) (Y i.succ))
      (hoff : w∉carrier) : AnalyticAt ℂ H w :=
    hAnal w (fun he => hRegular i _ hw (he.symm ▸ h0)) hoff
  refine ⟨hPos,hIm,hRe,marks.card,Y,hBot,hTop,hY,hPoleY,P,lb,ub,inv,hWT,hAn,hn,ha,?_,
    hTrim,hCap,hCover circle kind Hminus Δ pole k,hHits,hLo,hHi⟩
  intro i e j hij
  obtain ⟨hm,hj,hc,hi,hs⟩ := hFrag i e j hij
  exact ⟨hm,hj,hc,hi,fun t ht => (hs t ht).1⟩

end
end Nuttall.DeficitII
