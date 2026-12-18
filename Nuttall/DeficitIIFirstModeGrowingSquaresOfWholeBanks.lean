import Nuttall.DeficitIIFirstModeFixedSquareCauchyOfWholeNativeBanks
import Nuttall.DeficitIIGenericFixedSquareLimit

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Exhaust the physical native contour using the exact fixed-square
assembly at each radius. The only analytic inputs are local face data,
the common source banks, and the vanishing exterior flux. -/
theorem firstMode_hRep_of_growing_squares_with_whole_banks
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (HH : ℂ → D8Row) (stop : D10ActualStoppedContour)
    (b C₁ : ℝ) (χ : ℝ → ℝ)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (Hminus Hplus : D8StoppedArcIndex stop.E stop.N stop.R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex stop.E stop.N stop.R → ℝ → D8JumpMatrix)
    {δJump : ℝ} (pole : ℂ) (k : Fin 2) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents stop.E stop.N stop.R)
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D C₁ b χ j
    let H := fun z => (HH z).ofLp k
    let y := fun j s => ((A j).point s).im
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
    (∀ j, FirstModeNativeSequenceBankPair stop circle kind κ HH j (Δ j) (Hplus j) (Hminus j)) →
    (∀ j, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A j).support, ‖Δ j s‖ ≤ δJump) →
    (∀ j, AEStronglyMeasurable (Δ j) ((volume : Measure ℝ).restrict (A j).support)) →
    (∀ᶠ T : ℝ in atTop,
      0 < T ∧ (-T < pole.im ∧ pole.im < T) ∧ (-T < pole.re ∧ pole.re < T) ∧
      ∃ (n : ℕ) (Y : Fin (n+2)→ℝ),
        Y 0 = -T ∧ Y (Fin.last (n+1)) = T ∧ StrictMono Y ∧ pole.im ∉ Set.range Y ∧
        ∃ P : D8StoppedSquareBandCoordinates stop.E stop.N stop.R Y T carrier,
        ∃ lb ub : ∀ i : Fin (n+1), Fin (P.m i)→ℝ,
        ∃ inv : ∀ i : Fin (n+1), Fin (P.m i)→ℝ→ℝ,
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i-δ
    let cap := fun t => graphHorizontal W t (-T) T
    (∀ t : ℝ, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) ∧
    (∀ i z, z.im∈Ioo (lo i) (hi i) → z∉carrier → AnalyticAt ℂ H z) ∧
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
    (∀ i e j, P.label i e=Sum.inl j →
      let y := fun s => ((A j).point s).im
      (StrictMonoOn y (Icc (lb i e) (ub i e)) ∨ StrictAntiOn y (Icc (lb i e) (ub i e))) ∧
      (∀ s∈Ioo (lb i e) (ub i e), HasDerivAt (A j).point ((A j).tangent s) s) ∧
      ContinuousOn (fun s => ((A j).tangent s).im) (Ioo (lb i e) (ub i e)) ∧
      (∀ t∈Ioo (lo i) (hi i),
        inv i e t∈Ioo (lb i e) (ub i e) ∧ y (inv i e t)=t ∧
        (A j).point (inv i e t)=cartPoint (P.X i e.castSucc.succ t) t ∧
        P.X₁ i e.castSucc.succ t=((A j).tangent (inv i e t)).re/((A j).tangent (inv i e t)).im ∧
        ((A j).tangent (inv i e t)).im≠0) ∧
      (∀ t∈Ioo (lo i) (hi i), inv i e t∈(A j).support)) ∧
    (∀ δ i e j, P.label i e = Sum.inl j →
      P.start δ i e = min (inv i e (α δ i)) (inv i e (β δ i)) ∧
      P.stop δ i e = max (inv i e (α δ i)) (inv i e (β δ i))) ∧
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, ∀ t ∈ ({α δ i,β δ i} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T) ∧
    ((∀ j, IntegrableOn (G j) (A j).support volume) →
      D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k) ∧
    (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) ∧
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => cap (α δ i))
      (𝓝[>] (0:ℝ)) (𝓝 (cap (lo i)))) ∧
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => cap (β δ i))
      (𝓝[>] (0:ℝ)) (𝓝 (cap (hi i)))) ) →
    H pole = ∑ j, ∫ s in (A j).support, G j s := by
  intro A carrier H y W G outer hPole hOuter hBanks hBound hMeas hSquares
  have hI : ∀ j, IntegrableOn (G j) (A j).support volume :=
    firstMode_native_cauchy_integrable_off_augmented_carrier stop.E stop.N stop.R D C₁ b χ
      circle kind Hminus Δ hPole k (fun j => (hBanks j).2.1) hBound hMeas
  apply native_row_hRep_of_fixed_square_formulas stop.E stop.N stop.R HH circle kind Hminus Δ pole k hI hOuter
  filter_upwards [hSquares] with T ht
  obtain ⟨hT,hIm,hRe,n,Y,hBot,hTop,hY,hPoleY,P,lb,ub,inv,hWall,hLoc,hNatOrd,hAux,
    hFrag,hEnds,hCap,hCover,hHit,hLower,hUpper⟩ := ht
  have hc (v : ℝ) : graphHorizontal W v (-T) T =
      ∫ x in (-T)..T, W (cartPoint x v) := by
    unfold graphHorizontal
    apply intervalIntegral.integral_congr
    intro x _
    simp only [cartPoint,mul_comm Complex.I]
  have hs := firstMode_fixed_square_cauchy_of_whole_native_banks κ hκ HH stop b C₁ χ D
    circle kind hCircle Hminus Hplus Δ Y T pole k hT hBot hTop hY P lb ub inv
    hPole hWall hLoc hNatOrd hAux hFrag hEnds hCap hBanks hBound hMeas hCover hHit
    hLower hUpper hIm hRe hPoleY
  change H pole = cauchyArcCauchyScale 1 *
    ((graphHorizontal W (-T) (-T) T + (∫ y in (-T)..T, W (cartPoint T y)*I)) -
     (graphHorizontal W T (-T) T + (∫ y in (-T)..T, W (cartPoint (-T) y)*I))) +
    ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s at hs
  rw [hc (-T),hc T] at hs
  exact hs

end
end Nuttall.DeficitII
