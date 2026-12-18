import Nuttall.DeficitIIFirstModeGrowingSignedSquareBands
import Nuttall.DeficitIIFirstModeNativeCauchyIntegrable

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar CurvedRoot Metric
open scoped Topology BigOperators Interval Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 4500000 in
/-- The native representation needs no separate kernel integrability
premise once the actual minus traces and jump factors are controlled. -/
theorem firstMode_native_hRep_of_growing_bands_and_jump_bounds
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
    (∀ i, MemLp (Hminus i) 2 ((volume : Measure ℝ).restrict (A i).support)) →
    (∃ δ : ℝ, ∀ i, ∀ᵐ s ∂volume.restrict (A i).support, ‖Δ i s‖ ≤ δ) →
    (∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (A i).support)) →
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
  intro h W A y G carrier Bad outer hH hΔ hMeas hOuter hzC hAnal hBands
  obtain ⟨δ,hBound⟩ := hΔ
  exact firstMode_native_hRep_of_growing_signed_square_bands H E a b χ M R D C₁ Lip hLip hTip hOut
    hEnds hAxis circle kind Hminus Δ z k
    (firstMode_native_cauchy_integrable_off_augmented_carrier E M R D C₁ b χ circle kind Hminus Δ
      hzC k hH hBound hMeas) hOuter hzC hAnal hBands

end
end Nuttall.DeficitII
