import Nuttall.DeficitIIFirstModeSignedSaddleMiddleBanksOfFragments

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open LensEndpointActualLift RightStripBoundary PhysicalCutClearance EndpointPositivity
open scoped ComplexConjugate
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

/-- Whole-source L² and signed limits use named literal rows on the
same source. Separating this predicate keeps atlas proof data out of its type. -/
def FirstModeWholeSourceBanks {ν : Type*} (lProbe : Filter ν) (probe : Bool → ν → ℝ)
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (H : ℂ → D8Row) (src : D8StoppedArcIndex G.E G.N G.R)
    (Hp Hm : ℝ → D8Row) (Δ : ℝ → D8JumpMatrix) : Prop :=
  let A := d10StoppedSource G.E G.N G.R src
  MemLp Hp 2 (volume.restrict A.support) ∧ MemLp Hm 2 (volume.restrict A.support) ∧
  ∀ᵐ s ∂(volume : Measure ℝ).restrict A.support,
    Hp s = d8RowMul (Hm s) (1+Δ s) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind 1 (probe true v) src s))
      lProbe (𝓝 (Hp s)) ∧
    Tendsto (fun v => H (d10StoppedProbe circle kind (-1) (probe false v) src s))
      lProbe (𝓝 (Hm s))

/-- Construct the physical calendar and the actual sorted square atlas together
with the whole-support middle receipts on exactly its native sources. -/
theorem firstMode_actual_growing_atlas_with_middle_bank_receipts
    {e lam₀ ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (Sad : TempoA16Saddle e lam₀)
    {Q : Scales} {dlo dhi X ε R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X (ε^8) R₀ speed count par circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint Sad.a Sad.b 1) (d66Chart Sad 1) ru su dloU dhiU KU)
    (Lw : PhysicalEndpointInverseCertificate
      (endpointPoint Sad.a Sad.b (-1)) (d66Chart Sad (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|Sad.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint Sad.a Sad.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = Lw.Z)
    (hρ : (ε^8) ∈ Ioc 0 (d8OperatorRhoMax Q))
    (hBandρ : (ε^8) ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1)))))
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁)
    (hDepth : Q.V*Q.S≤par 1) (hb : 0 < par 1)
    (hMargin : (ε^8)<Q.my*Q.S) (hGeometryR : 2*(ε^8)≤Q.R) (hGeometryS : Q.U*(2*(ε^8))≤Q.S)
    (hCut : Q.C₁*(ε^8)<Q.S) (hCurv : Q.K*(2*(ε^8))<(1/2:ℝ)/Q.V)
    (hEnds : supportCut par X (-(par 1))=par 0 ∧ supportCut par X (par 1)=par 0)
    (χ₁ χ₂ : ℝ → ℝ)
    (hχ : ∀ y∈Ioo (-(par 1)) (par 1),
      HasDerivAt (supportCut par X) (χ₁ y) y ∧ HasDerivAt χ₁ (χ₂ y) y)
    (hχC : ContinuousOn (supportCut par X) (Icc (-(par 1)) (par 1)))
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) lProbe (𝓝[>] (0:ℝ)))
    {q p : ℕ} {u h R lam d Xr L η B₀ K S : ℝ} {W : Set ℂ}
    (c : Fin p → ℂ)
    (hTube : (max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hRad : ∀ tip, (J.contour.E tip).ρ < Q.my*Q.t₀)
    (hCont : ∀ y∈Ioo (-(par 1)) (par 1), ContinuousAt (supportCut par X) y)
    (HS : SzegoLocalTubeData (par 0) (par 1) Xr L η B₀ K (supportCut par X)
      (deriv (supportCut par X)) (firstModeLog d)
      (physicalCutTube (curvedCut (par 1) (supportCut par X)) S) (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u) (hh : 0 < h)
    (hR : ε^8 ≤ R) (hS : (2*max (Q.c₁/Q.m) 1)*(ε^8) < S)
    (hCross : 0 < supportCut par X 0 - ε^8)
    (ha : par 0 = u-h) (hb₂ : (par 1)^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hCentralL : c64CentralLo J.contour < 0) (hCentralU : 0 < c64CentralHi J.contour)
    (hI : Integrable (firstModeSourceDensity q p (par 0) (par 1) d ε (supportCut par X) c)) :
    let E := J.contour.E
    let M := J.contour.N
    let Rs := J.contour.R
    let D := fun tip => (J.frame tip).D
    let b := par 1
    let χ := supportCut par X
    let Native := D8StoppedArcIndex E M Rs
    let Par := D8AugmentedHeightParent E M Rs
    let C := d8AugmentedHeightParentCarrier E M Rs D Q.C₁ b χ
    let carrier := ⋃ par : Par, C par
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M Rs)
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
        ((A j).point (d8StoppedNativeHeightEndpoint E M Rs j)).im ∈ marks₀) ∧
      (actualEndpointProfileEndpointHeights E Q.C₁ (ε^8) Q.c₁
        (fun tip bank => if tip then J.stopU bank else J.stopL bank)) ⊆ (marks₀ : Set ℝ) ∧
    ∀ᶠ T : ℝ in atTop, ∀ {n : ℕ} (Y : Fin (n+2) → ℝ),
    Y 0 = -T → Y (Fin.last (n+1)) = T → StrictMono Y →
    Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) →
    let marks := insert (-T) (insert T marks₀)
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∃ band : Fin (n+1) ≃ B, (∀ i, (band i).1=(Y i.castSucc,Y i.succ)) ∧
    ∃ rows : ∀ e : B, ∀ par : Par, D8HeightBandArcRows (C par) e.1.1 e.1.2,
    ∃ P : D8StoppedSquareBandCoordinates E M Rs (n:=n) Y T carrier,
    ∃ ord : ∀ i, Fin (P.m i) ≃ Sigma (fun par : Par => Fin (rows (band i) par).count),
      (∀ i e, P.label i e=(ord i e).1) ∧
      (∀ i e t,
        P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t) ∧
    ∃ lb ub : ∀ i : Fin (n+1), Fin (P.m i) → ℝ,
    ∃ inv : ∀ i : Fin (n+1), Fin (P.m i) → ℝ → ℝ,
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
      (∀ i : Fin (n+1), ∀ t ∈ Ioo (Y i.castSucc) (Y i.succ), t ∉ (marks₀ : Set ℝ)) ∧
      (∀ (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
        (Hminus : D8StoppedArcIndex E M Rs → ℝ → D8Row)
        (Δ : D8StoppedArcIndex E M Rs → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2),
        let G := fun j s =>
          (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
            ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
        (∀ j, IntegrableOn (G j) (A j).support volume) →
        D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k) ∧
      ∀ (right : Bool) (splice : Option Bool)
        (child : Fin (J.contour.R right (Sum.inr splice)).cells.count),
      let src : D8StoppedArcIndex E M Rs := ⟨Sum.inr (right,Sum.inr splice),child⟩
      let pt := (d10StoppedSource E M Rs src).point
      let ell := upperVerticalGConstant (par 0) u h R lam ε
      let H := firstModeStoppedH J.contour q p (par 0) (par 1) u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p (par 0) (par 1) u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      FirstModeWholeSourceBanks lProbe probe J.contour circle (fun _ => d8StoppedLipParent_direction)
        H src (fun s => Raw tagW (pt s)) (fun s => Raw tagE (pt s))
        (fun s => firstModeLensDelta (q:ℝ) (par 0) (par 1) d χ (pt s)
          (phaseWithRoot (par 0) u h R lam ε (pt s) (curvedRoot (par 0) (par 1) χ (pt s)))) := by

  intro E M Rs D b χ Native Par C carrier A y
  obtain ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,hTail⟩ :=
    firstMode_actual_native_growing_squares_with_rows_and_edge_fragments
      Sad J U Lw he heSmall hbudget hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge
      hDepth hb hMargin hGeometryR hGeometryS hCut hCurv hEnds χ₁ χ₂ hχ hχC
  have hρ' : ε^8 ∈ Ioc 0 Q.ρmax := ⟨hρ.1,hBandρ.2.trans (min_le_left _ _)⟩
  have hBanks := firstMode_signed_saddle_middle_banks_of_same_fragments
    probe hProbe J Sad U Lw he heSmall hbudget hTip hsu hsl hrl hU hL hSmall hdlo hdhi
    hDepth hρ' c hTube hRad hCont HS hd hu hh hR hS hCross ha hb₂ hDegree hCentralL hCentralU
    hI marks
  refine ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,?_⟩
  refine (hTail.and hBanks).mono ?_
  intro T hBoth
  obtain ⟨hT,hB⟩ := hBoth
  intro n Y hLeft hRight hStrict hRange
  obtain ⟨band,hBand,rows,P,ord,hLabel,hCoord,lb,ub,inv,hFrag,hTrim,hRegular,hCover⟩ :=
    hT Y hLeft hRight hStrict hRange
  refine ⟨band,hBand,rows,P,ord,hLabel,hCoord,lb,ub,inv,hFrag,hTrim,hRegular,hCover,?_⟩
  have hm {t : ℝ} (ht : t ∈ marks) : t ∈ Set.range Y := by
    rw [hRange]
    exact Or.inr ht
  intro right splice child
  exact hB right splice child Y hStrict (hm h0) (hm (hSeam false)) (hm (hSeam true))
    P band hBand rows ord hLabel hCoord inv hContact lb ub hFrag hEnd

end
end Nuttall.DeficitII
