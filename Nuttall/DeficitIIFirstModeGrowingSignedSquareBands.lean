import Nuttall.DeficitIIFirstModeFixedSquareSignedCarrier
import Nuttall.DeficitIIFirstModeCenteredSquareExhaustion

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar CurvedRoot Metric
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Exhaustion of the actual augmented square bands. The conclusion
represents the same native row on the original oriented sources.
The growing-square hypotheses ask for band coordinates, traces and
integrability, not the desired Cauchy formula. -/
theorem firstMode_finite_squares_of_growing_signed_square_bands
    (H : ℂ → D8Row) (E : Bool → CauchyLensEndpointAssemblyData) (a b : ℝ)
    (χ : ℝ → ℝ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (z : ℂ) (k : Fin 2) :
    let h := fun w => (H w).ofLp k
    let W := fun w => h w/(w-z)
    let A := d10StoppedSource E M R
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind j:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t
    let Bad := ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) +
       (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) +
       (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    z ∉ carrier →
    (∀ w∉Bad, w.im ≠ 0 → AnalyticAt ℂ h w) →
    (∀ᶠ T : ℝ in atTop,
      0 < T ∧ (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
      ∃ (n : ℕ) (Y : Fin (n+2) → ℝ),
        Y 0 = -T ∧ Y (Fin.last (n+1)) = T ∧ StrictMono Y ∧
        (0:ℝ) ∈ Set.range Y ∧ z.im ∉ Set.range Y ∧
        ∃ P : D8StoppedSquareBandCoordinates E M R Y T carrier,
          let C := fun y => graphHorizontal W y (-T) T
          (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) ∧
          (∀ t∈Icc (-T) T, ContinuousAt h (cartPoint (-T) t) ∧ ContinuousAt h (cartPoint T t)) ∧
          D8StoppedSquareBandReceipts P h circle kind Hminus Δ z k) →
    (∀ᶠ T : ℝ in atTop, h z = cauchyArcCauchyScale 1 * outer T +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s) := by
  intro h W A y G carrier Bad outer hInt hzC hAnal hBands
  filter_upwards [hBands] with T ht
  obtain ⟨hT,hzi,hzr,n,Y,hBot,hTop,hY,hZero,hPole,P,hHits,hLo,hUp,hWall,hRec⟩ := ht
  have hc (v : ℝ) : graphHorizontal W v (-T) T =
      ∫ x in (-T)..T, W (cartPoint x v) := by
    unfold graphHorizontal
    apply intervalIntegral.integral_congr
    intro x _
    simp only [cartPoint,mul_comm Complex.I]
  have hs := firstMode_fixed_square_of_signed_carrier h E a b χ M R D C₁ Lip hLip hTip hOut hEnds hAxis
    circle kind Hminus Δ z k T hT Y hBot hTop hY hZero P
    hHits hInt hLo hUp hzi hzr hPole hzC hAnal hWall hRec
  change h z = cauchyArcCauchyScale 1 * outer T +
    ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s
  change h z = cauchyArcCauchyScale 1 *
    ((graphHorizontal W (-T) (-T) T + (∫ y in (-T)..T, W (cartPoint T y)*I)) -
     (graphHorizontal W T (-T) T + (∫ y in (-T)..T, W (cartPoint (-T) y)*I))) +
    ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s at hs
  rw [hc (-T),hc T] at hs
  exact hs

set_option maxHeartbeats 4500000 in
theorem firstMode_native_hRep_of_growing_signed_square_bands
    (H : ℂ → D8Row) (E : Bool → CauchyLensEndpointAssemblyData) (a b : ℝ)
    (χ : ℝ → ℝ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (z : ℂ) (k : Fin 2) :
    let h := fun w => (H w).ofLp k
    let W := fun w => h w/(w-z)
    let A := d10StoppedSource E M R
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind j:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t
    let Bad := ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) +
       (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) +
       (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    Tendsto outer atTop (𝓝 0) →
    z ∉ carrier →
    (∀ w∉Bad, w.im ≠ 0 → AnalyticAt ℂ h w) →
    (∀ᶠ T : ℝ in atTop,
      0 < T ∧ (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
      ∃ (n : ℕ) (Y : Fin (n+2) → ℝ),
        Y 0 = -T ∧ Y (Fin.last (n+1)) = T ∧ StrictMono Y ∧
        (0:ℝ) ∈ Set.range Y ∧ z.im ∉ Set.range Y ∧
        ∃ P : D8StoppedSquareBandCoordinates E M R Y T carrier,
          let C := fun y => graphHorizontal W y (-T) T
          (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) ∧
          (∀ t∈Icc (-T) T, ContinuousAt h (cartPoint (-T) t) ∧ ContinuousAt h (cartPoint T t)) ∧
          D8StoppedSquareBandReceipts P h circle kind Hminus Δ z k) →
    h z = ∑ j, ∫ s in (A j).support, G j s := by
  intro h W A y G carrier Bad outer hInt hOuter hzC hAnal hBands
  exact native_row_hRep_of_fixed_square_formulas E M R H circle kind Hminus Δ z k
    hInt hOuter
    (firstMode_finite_squares_of_growing_signed_square_bands H E a b χ M R D C₁ Lip hLip hTip hOut hEnds hAxis
      circle kind Hminus Δ z k hInt hzC hAnal hBands)

set_option maxHeartbeats 4500000 in
/-- Use the original finite bands and their exact native jump with a nonzero normalization. -/
theorem firstMode_centered_hRep_of_growing_signed_square_bands
    (H : ℂ → D8Row) (V : D8Row) (E : Bool → CauchyLensEndpointAssemblyData) (a b : ℝ)
    (χ : ℝ → ℝ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      (d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ i, (M bank i).closedSource)
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (z : ℂ) (k : Fin 2) :
    let h := fun w => (H w).ofLp k
    let W := fun w => h w/(w-z)
    let A := d10StoppedSource E M R
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind j:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t
    let Bad := ((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    Tendsto (c113SquareFlux (fun w => h w-V.ofLp k) z) atTop (𝓝 0) →
    (∀ᶠ T : ℝ in atTop,
      IntervalIntegrable (fun x => W (cartPoint x (-T))) volume (-T) T ∧
      IntervalIntegrable (fun y => W (cartPoint T y)*I) volume (-T) T ∧
      IntervalIntegrable (fun x => W (cartPoint x T)) volume (-T) T ∧
      IntervalIntegrable (fun y => W (cartPoint (-T) y)*I) volume (-T) T) →
    z ∉ carrier →
    (∀ w∉Bad, w.im ≠ 0 → AnalyticAt ℂ h w) →
    (∀ᶠ T : ℝ in atTop,
      0 < T ∧ (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
      ∃ (n : ℕ) (Y : Fin (n+2) → ℝ),
        Y 0 = -T ∧ Y (Fin.last (n+1)) = T ∧ StrictMono Y ∧
        (0:ℝ) ∈ Set.range Y ∧ z.im ∉ Set.range Y ∧
        ∃ P : D8StoppedSquareBandCoordinates E M R Y T carrier,
          let C := fun y => graphHorizontal W y (-T) T
          (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) ∧
          (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ))
            (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) ∧
          (∀ t∈Icc (-T) T, ContinuousAt h (cartPoint (-T) t) ∧ ContinuousAt h (cartPoint T t)) ∧
          D8StoppedSquareBandReceipts P h circle kind Hminus Δ z k) →
    h z = V.ofLp k + ∑ j, ∫ s in (A j).support, G j s := by
  intro h W A y G carrier Bad hInt hLim hSides hzC hAnal hBands
  have hSq := firstMode_finite_squares_of_growing_signed_square_bands H E a b χ M R D C₁ Lip hLip hTip hOut hEnds hAxis
      circle kind Hminus Δ z k hInt hzC hAnal hBands
  apply c114_native_centered_rep_of_raw_squares E M R H V circle kind Hminus Δ z k hInt hLim
  filter_upwards [hBands,hSides,hSq] with T ht hS hF
  exact ⟨ht.2.1,ht.2.2.1,hS.1,hS.2.1,hS.2.2.1,hS.2.2.2,hF⟩

end
end Nuttall.DeficitII
