import Nuttall.DeficitIIFirstModeFixedSquareWallLimit
import Nuttall.DeficitIIFirstModeFixedSquareFromBandReceipts

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- B87 on the same physical atlas, deriving the trimmed vertical-wall
limit from the already required continuity on both walls. -/
theorem firstMode_fixed_square_from_continuous_walls
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData) (b : ℝ)
    (χ : ℝ → ℝ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) (T : ℝ) (hT : 0 < T) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T)
    (hY : StrictMono Y)
    (P : D8StoppedSquareBandCoordinates E M R Y T
      (⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t)) :
    let W := fun w => H w/(w-z)
    let C := fun y => graphHorizontal W y (-T) T
    let V := fun y => W (cartPoint T y)*I-W (cartPoint (-T) y)*I
    let outer := (C (-T) + (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      (C T + (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t
    (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ)) (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ)) (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) →
    (-T < z.im ∧ z.im < T) → (-T < z.re ∧ z.re < T) →
    z.im ∉ Set.range Y → z ∉ carrier →
    (∀ (i : Fin (n+1)) w, w.im∈Ioo (Y i.castSucc) (Y i.succ) → w∉carrier → AnalyticAt ℂ H w) →
    (∀ t∈Icc (-T) T, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    D8StoppedSquareBandReceipts P H circle kind Hminus Δ z k →
    H z = cauchyArcCauchyScale 1 * outer +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s := by
  intro W C V outer A y G carrier hHits hInt hLower hUpper hzim hzre hzY hzC
    hLoc hWallC hRec
  exact firstMode_fixed_square_from_band_receipts H E b χ M R D C₁
    circle kind Hminus Δ z k T Y hBot hTop hY P
    hHits hInt hLower hUpper
    (firstMode_fixed_square_wall_limit H z hT hzre Y hBot hTop hY hWallC)
    hzim hzre hzY hzC hLoc hWallC hRec

end
end Nuttall.DeficitII
