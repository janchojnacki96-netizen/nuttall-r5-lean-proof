import Nuttall.DeficitIIFirstModeFixedSquareFromContinuousWalls
import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrier
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar CurvedRoot Metric
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Fixed square identity from the actual signed chart carrier and
nonreal analyticity, with zero explicitly included as a height mark. -/
theorem firstMode_fixed_square_of_signed_carrier
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData) (a b : ℝ)
    (χ : ℝ → ℝ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ)
    (Lip : Bool → Set ℂ)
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
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) (T : ℝ) (hT : 0 < T) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T)
    (hY : StrictMono Y) (hZero : (0:ℝ) ∈ Set.range Y)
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
    (∀ w : ℂ, w ∉ (((⋃ i, (A i).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ)) →
      w.im ≠ 0 → AnalyticAt ℂ H w) →
    (∀ t∈Icc (-T) T, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    D8StoppedSquareBandReceipts P H circle kind Hminus Δ z k →
    H z = cauchyArcCauchyScale 1 * outer +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s := by
  intro W C V outer A y G carrier hHits hInt hLower hUpper hzim hzre hzY hzC hAnal hWall hRec
  have heq := firstMode_refined_bad_eq_augmented_height_carrier E M R D Lip hLip hTip hOut hEnds hAxis
  have hLoc (i : Fin (n+1)) (v : ℂ)
      (hv : v.im ∈ Ioo (Y i.castSucc) (Y i.succ)) (hoff : v ∉ carrier) : AnalyticAt ℂ H v := by
    apply hAnal v
    · intro hBad
      apply hoff
      change v ∈ ⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t
      rw [← heq]
      exact hBad
    · intro hv0
      obtain ⟨j,hj⟩ := hZero
      have h₁ : Y i.castSucc < Y j := by rw [hj,← hv0]; exact hv.1
      have h₂ : Y j < Y i.succ := by rw [hj,← hv0]; exact hv.2
      have h₁' := hY.lt_iff_lt.mp h₁
      have h₂' := hY.lt_iff_lt.mp h₂
      change i.val < j.val at h₁'
      change j.val < i.val+1 at h₂'
      omega
  exact firstMode_fixed_square_from_continuous_walls H E b χ M R D C₁
    circle kind Hminus Δ z k T hT Y hBot hTop hY P
    hHits hInt hLower hUpper hzim hzre hzY hzC hLoc hWall hRec

end
end Nuttall.DeficitII
