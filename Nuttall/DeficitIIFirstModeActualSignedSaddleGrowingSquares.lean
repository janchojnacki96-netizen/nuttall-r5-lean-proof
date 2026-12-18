import Nuttall.DeficitIIFirstModeActualSignedSaddleCalendar
import Nuttall.DeficitIIFirstModeActualNativeGrowingSquaresOfCalendar

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open RightStripBoundary LensEndpointActualLift LensHorizontalOverlap EndpointPositivity
open scoped Interval BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

/-- Feed the enlarged actual signed-saddle calendar into the growing squares.
The same native arcs and inverse charts supply all finite-height fibres. -/
theorem firstMode_actual_native_growing_squares_of_signed_saddle_retaining_endpoint_marks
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
    Y 0= -T → Y (Fin.last (n+1))=T → StrictMono Y →
    Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) →
    let marks := insert (-T) (insert T marks₀)
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∃ band : Fin (n+1) ≃ B, (∀ i, (band i).1=(Y i.castSucc,Y i.succ)) ∧
    ∃ rows : ∀ e : B, ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2,
    ∃ l r : ∀ e : B, ∀ j : Native, Fin (rows e (Sum.inl j)).count → ℝ,
    ∃ inv : ∀ e : B, ∀ j : Native, Fin (rows e (Sum.inl j)).count → ℝ → ℝ,
      (∀ e j f,
        (StrictMonoOn (y j) (Icc (l e j f) (r e j f)) ∨ StrictAntiOn (y j) (Icc (l e j f) (r e j f))) ∧
        (∀ s∈Ioo (l e j f) (r e j f), HasDerivAt (A j).point ((A j).tangent s) s) ∧
        ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (l e j f) (r e j f)) ∧
        (∀ t∈Ioo e.1.1 e.1.2,
          inv e j f t∈Ioo (l e j f) (r e j f) ∧ y j (inv e j f t)=t ∧
          (A j).point (inv e j f t)=cartPoint ((rows e (Sum.inl j)).X f t) t ∧
          (rows e (Sum.inl j)).X₁ f t=((A j).tangent (inv e j f t)).re/((A j).tangent (inv e j f t)).im ∧
          ((A j).tangent (inv e j f t)).im≠0) ∧
        (∀ t∈Ioo e.1.1 e.1.2, inv e j f t∈(A j).support)) ∧
    ∃ P : D8StoppedSquareBandCoordinates E M R (n:=n) Y T carrier,
    ∃ ord : ∀ i, Fin (P.m i) ≃ Sigma (fun p : Par => Fin (rows (band i) p).count),
      (∀ i e, P.label i e=(ord i e).1) ∧
      (∀ i e t,
        P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t) ∧
      (∀ δ i e, (P.start δ i e,P.stop δ i e) =
        match ord i e with
        | ⟨Sum.inl j,s⟩ =>
          (min (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)),
           max (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)))
        | ⟨Sum.inr _,_⟩ => (0,0)) ∧
      ∀ (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
        (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
        (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2),
        let G := fun j s =>
          (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
            ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
        (∀ j, IntegrableOn (G j) (A j).support volume) →
        D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k := by
  intro E M R D b χ Native Par C carrier A y
  obtain ⟨exit,old,hK,hRay,hExt,_,hEnd,hStat,hContact,hAxis,marks,hSub,hProfile,hSeam,hCross,_,_⟩ :=
    firstMode_actual_native_calendar_of_signed_saddle S J U L he heSmall hbudget
      hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge hDepth hb
      hMargin hR hS hCut.le hCurv hEnds hχC
  have hSeed := (firstMode_actual_native_stationary_of_signed_saddle S J U L he heSmall
    hbudget hTip hsu hsl hrl hU hL hρ.1 hSmall hdlo hdhi).1
  refine ⟨marks,hSub hK.1,hSeam,⟨hSub hK.2.1,hSub hK.2.2⟩,
    (fun tip => hSub (hRay tip)),(fun tip => ⟨hSub (hExt tip).1,hSub (hExt tip).2⟩),
    (fun p q hn z hz => hSub (hContact p q hn z hz)),
    (fun j z hsz hcut => hCross j (false,none) z hsz (Or.inl hcut)),
    (fun j tip k z hsz hz => hCross j (tip,k) z hsz (Or.inr hz)),
    (fun j => ⟨hSub (hEnd j).1,hSub (hEnd j).2⟩),hProfile,?_⟩
  apply firstMode_actual_native_growing_squares_of_calendar
    J hb hρ.1 hSmall hDepth hCut hSeed marks exit χ₁ χ₂ hχ hχC
  · exact fun p q hn z hz => hSub (hContact p q hn z hz)
  · exact ⟨hSub hK.2.1,hSub hK.2.2⟩
  · exact fun tip => hSub (hRay tip)
  · exact fun tip => ⟨hSub (hExt tip).1,hSub (hExt tip).2⟩
  · exact fun j => ⟨hSub (hEnd j).1,hSub (hEnd j).2⟩
  · exact fun _ hLev => firstMode_actual_native_finite_height_of_signed_saddle
      S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ.1 hSmall hdlo hdhi hLev
  · exact fun j s hs hz => hSub (hStat j s hs hz)
  · intro tip k
    obtain ⟨ht,hI,h0,he',hs⟩ := hAxis tip k
    exact ⟨ht,hI,hSub h0,hSub he',fun t hm hd => hSub (hs t hm hd)⟩

/-- The legacy projection keeps the original signature. -/
theorem firstMode_actual_native_growing_squares_of_signed_saddle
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
    ∀ᶠ T : ℝ in atTop, ∀ {n : ℕ} (Y : Fin (n+2) → ℝ),
    Y 0= -T → Y (Fin.last (n+1))=T → StrictMono Y →
    Set.range Y = ({-T,T} : Set ℝ) ∪ (marks₀ : Set ℝ) →
    let marks := insert (-T) (insert T marks₀)
    let B := (d8ActualTrimmedSquareHeightGaps marks (-T) T : Set (ℝ×ℝ))
    ∃ band : Fin (n+1) ≃ B, (∀ i, (band i).1=(Y i.castSucc,Y i.succ)) ∧
    ∃ rows : ∀ e : B, ∀ p : Par, D8HeightBandArcRows (C p) e.1.1 e.1.2,
    ∃ l r : ∀ e : B, ∀ j : Native, Fin (rows e (Sum.inl j)).count → ℝ,
    ∃ inv : ∀ e : B, ∀ j : Native, Fin (rows e (Sum.inl j)).count → ℝ → ℝ,
      (∀ e j f,
        (StrictMonoOn (y j) (Icc (l e j f) (r e j f)) ∨ StrictAntiOn (y j) (Icc (l e j f) (r e j f))) ∧
        (∀ s∈Ioo (l e j f) (r e j f), HasDerivAt (A j).point ((A j).tangent s) s) ∧
        ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (l e j f) (r e j f)) ∧
        (∀ t∈Ioo e.1.1 e.1.2,
          inv e j f t∈Ioo (l e j f) (r e j f) ∧ y j (inv e j f t)=t ∧
          (A j).point (inv e j f t)=cartPoint ((rows e (Sum.inl j)).X f t) t ∧
          (rows e (Sum.inl j)).X₁ f t=((A j).tangent (inv e j f t)).re/((A j).tangent (inv e j f t)).im ∧
          ((A j).tangent (inv e j f t)).im≠0) ∧
        (∀ t∈Ioo e.1.1 e.1.2, inv e j f t∈(A j).support)) ∧
    ∃ P : D8StoppedSquareBandCoordinates E M R (n:=n) Y T carrier,
    ∃ ord : ∀ i, Fin (P.m i) ≃ Sigma (fun p : Par => Fin (rows (band i) p).count),
      (∀ i e, P.label i e=(ord i e).1) ∧
      (∀ i e t,
        P.X i e.castSucc.succ t=(rows (band i) (ord i e).1).X (ord i e).2 t ∧
        P.X₁ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₁ (ord i e).2 t ∧
        P.X₂ i e.castSucc.succ t=(rows (band i) (ord i e).1).X₂ (ord i e).2 t) ∧
      (∀ δ i e, (P.start δ i e,P.stop δ i e) =
        match ord i e with
        | ⟨Sum.inl j,s⟩ =>
          (min (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)),
           max (inv (band i) j s ((band i).1.1+δ)) (inv (band i) j s ((band i).1.2-δ)))
        | ⟨Sum.inr _,_⟩ => (0,0)) ∧
      ∀ (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
        (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
        (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (pole : ℂ) (k : Fin 2),
        let G := fun j s =>
          (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
            ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
        (∀ j, IntegrableOn (G j) (A j).support volume) →
        D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k := by
  intro E M R D b χ Native Par C carrier A y
  obtain ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hCut',hAxis,_,_,hTail⟩ :=
    firstMode_actual_native_growing_squares_of_signed_saddle_retaining_endpoint_marks
      S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ hBandρ hSmall hdlo hdhi hLarge
      hDepth hb hMargin hR hS hCut hCurv hEnds χ₁ χ₂ hχ hχC
  exact ⟨marks,h0,hSeam,hEdges,hRay,hCircle,hContact,hCut',hAxis,hTail⟩

end
end Nuttall.DeficitII
