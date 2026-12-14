import Nuttall.DeficitIIFirstModeFixedSquareFromPhysicalAtlas
import Nuttall.DeficitIIFirstModeSquareBandReceipts

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Actual fixed square from the finite ordered augmented physical atlas.
The unique pole face and all no-pole receipts are proved, not supplied
as per-slab data. All contour sources, densities, orientation, fixes
and the two limits use the same actual stopped H. -/
theorem firstMode_fixed_square_from_band_receipts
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
    (z : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ)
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
    Tendsto (fun δ : ℝ => ∑ i : Fin (n+1), ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, W (cartPoint T t)*I) -
        (∫ t in (-T)..T, W (cartPoint (-T) t)*I))) →
    (-T < z.im ∧ z.im < T) → (-T < z.re ∧ z.re < T) →
    z.im ∉ Set.range Y → z ∉ carrier →
    (∀ (i : Fin (n+1)) w, w.im∈Ioo (Y i.castSucc) (Y i.succ) → w∉carrier → AnalyticAt ℂ H w) →
    (∀ t∈Icc (-T) T, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    D8StoppedSquareBandReceipts P H circle kind Hminus Δ z k →
    H z = cauchyArcCauchyScale 1 * outer +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s := by
  intro W C V outer A y G carrier hHits hInt hLower hUpper hWall hzim hzre hzY hzC
    hLoc hWallC hRec
  unfold D8StoppedSquareBandReceipts at hRec
  exact firstMode_fixed_square_of_physical_height_atlas H E b χ M R D C₁
    circle kind Hminus Δ z k T Y hBot hTop hY
    P.m P.X P.X₁ P.X₂ P.label P.start P.stop
    hHits hInt hRec.1 hLower hUpper hWall hzim hzre hzY hzC
    P.first P.last P.strict P.jets P.edgeSet P.fibres hLoc hWallC hRec.2

end
end Nuttall.DeficitII
