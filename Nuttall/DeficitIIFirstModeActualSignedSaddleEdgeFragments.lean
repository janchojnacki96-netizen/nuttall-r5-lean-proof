import Nuttall.DeficitIIFirstModeActualSignedSaddleCalendar
import Nuttall.DeficitIIFirstModeActualSignedSaddleRegularNativeTrims

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- Produce the edge-indexed native fragment data for the exact physical square, retaining its trim endpoints and its native integral cover. -/
theorem firstMode_actual_native_growing_squares_with_edge_fragments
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
    ∀ᶠ T : ℝ in atTop, ∀ {n : ℕ} (Y : Fin (n+2) → ℝ),
    Y 0 = -T → Y (Fin.last (n+1)) = T → StrictMono Y →
    Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) →
    ∃ P : D8StoppedSquareBandCoordinates E M R (n:=n) Y T carrier,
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
      ∀ (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
        (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
        (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2),
        let G := fun j s =>
          (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
            ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
        (∀ j, IntegrableOn (G j) (A j).support volume) →
        D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k := by
  intro E M R D b χ Native Par C carrier A y
  obtain ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,hTail⟩ :=
    firstMode_actual_native_growing_squares_with_regular_native_trims
      S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge
      hDepth hb hMargin hR hS hCut hCurv hEnds χ₁ χ₂ hχ hχC
  refine ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hOld,hAxis,hEnd,hProfile,?_⟩
  filter_upwards [hTail] with T hT
  intro n Y hLeft hRight hStrict hRange
  obtain ⟨band,hBand,rows,l,r,v,hInv,P,ord,hLabel,hCoord,hTrim,hRegular,hSame,hCover⟩ :=
    hT Y hLeft hRight hStrict hRange
  let lb (i : Fin (n+1)) (e : Fin (P.m i)) : ℝ :=
    match ord i e with
    | ⟨Sum.inl j,f⟩ => l (band i) j f
    | ⟨Sum.inr _,_⟩ => 0
  let ub (i : Fin (n+1)) (e : Fin (P.m i)) : ℝ :=
    match ord i e with
    | ⟨Sum.inl j,f⟩ => r (band i) j f
    | ⟨Sum.inr _,_⟩ => 0
  let inv (i : Fin (n+1)) (e : Fin (P.m i)) : ℝ → ℝ :=
    match ord i e with
    | ⟨Sum.inl j,f⟩ => v (band i) j f
    | ⟨Sum.inr _,_⟩ => fun _ => 0
  have hIndex (i : Fin (n+1)) (e : Fin (P.m i)) (j : Native) (hj : P.label i e = Sum.inl j) :
      ∃ f : Fin (rows (band i) (Sum.inl j)).count, ord i e = ⟨Sum.inl j,f⟩ := by
    rcases hOrd : ord i e with ⟨x,f⟩
    have hh := (hLabel i e).symm.trans hj
    try rw [hOrd] at hh
    change x = Sum.inl j at hh
    subst x
    exact ⟨f,by first | rfl | exact hOrd⟩
  refine ⟨P,lb,ub,inv,?_,?_,hRegular,hCover⟩
  · intro i e j hj
    obtain ⟨f,hf⟩ := hIndex i e j hj
    have hl : lb i e = l (band i) j f := by simp only [lb,hf]
    have hr : ub i e = r (band i) j f := by simp only [ub,hf]
    have hv : inv i e = v (band i) j f := by simp only [inv,hf]
    rw [hl,hr,hv]
    obtain ⟨hMono,hDiff,hCont,hV,_⟩ := hInv (band i) j f
    obtain ⟨_,hPoint⟩ := hSame i e j f hf
    refine ⟨hMono,hDiff,hCont,?_,fun t ht => ⟨(hPoint t ht).2.2.2.1,(hPoint t ht).2.2.2.2⟩⟩
    intro t ht
    have ht' : t ∈ Ioo (band i).1.1 (band i).1.2 := by rw [hBand i]; exact ht
    obtain ⟨hOpen,hY,_,hDX,hNZ⟩ := hV t ht'
    have hX₁ : P.X₁ i e.castSucc.succ t = (rows (band i) (Sum.inl j)).X₁ f t :=
      (hCoord i e t).2.1.trans (congrArg (fun z : Sigma (fun v₀ : Par => Fin (rows (band i) v₀).count) =>
        (rows (band i) z.1).X₁ z.2 t) hf)
    exact ⟨hOpen,hY,(hPoint t ht).2.2.1,hX₁.trans hDX,hNZ⟩
  · intro δ i e j hj
    obtain ⟨f,hf⟩ := hIndex i e j hj
    have hh := hTrim δ i e
    simpa only [hf,hBand i,inv, Prod.mk.injEq] using hh

end
end Nuttall.DeficitII
