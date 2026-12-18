import Nuttall.DeficitIIFirstModeNativeSequenceBankFamilyCases
import Nuttall.DeficitIIFirstModeNativeCauchyIntegrable
import Nuttall.DeficitIActualStoppedSquareCoordinatesSameNativeCover
import Nuttall.DeficitIIFirstModeSquareBandReceiptsFromSourceSequence

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Plug one entire physical source family into one square. Its L²
traces, the bounded measurable jump and off-carrier pole supply the
integrability demanded by the exact atlas cover on that very square. -/
theorem firstMode_square_band_receipts_of_whole_native_banks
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
    {δJump : ℝ} {n : ℕ} (Y : Fin (n+2)→ℝ) (T : ℝ) (pole : ℂ) (k : Fin 2)
    (P : D8StoppedSquareBandCoordinates stop.E stop.N stop.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D C₁ b χ j))
    (lb ub : ∀ i : Fin (n+1), Fin (P.m i)→ℝ)
    (inv : ∀ i : Fin (n+1), Fin (P.m i)→ℝ→ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents stop.E stop.N stop.R)
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D C₁ b χ j
    let H := fun z => (HH z).ofLp k
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i-δ
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-pole))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let trim := fun j δ => ((A j).support ∩
      {s : ℝ | ∀ v∈Set.range Y, δ≤|((A j).point s).im-v|}) ∩ {s : ℝ | |((A j).point s).im|≤T}
    let localNative := fun (δ : ℝ) (i : Fin (n+1)) (j : Fin (P.m i)) =>
      match P.label i j with
      | Sum.inl l => ∫ s in P.start δ i j..P.stop δ i j, G l s
      | Sum.inr _ => 0
    pole∉carrier →
    (∀ t : ℝ, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    (∀ i z, z.im∈Ioo (lo i) (hi i) → z∉carrier → AnalyticAt ℂ H z) →
    (∀ i e j, P.label i e=Sum.inl j → ∀ y∈Ioo (lo i) (hi i), ∀ t : Fin 2, ∃ w v : ℂ,
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 w) ∧
      Tendsto (fun z => (HH z).ofLp t) (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v)) →
    (∀ i e j, P.label i e=Sum.inr j → ∀ y∈Ioo (lo i) (hi i), ∃ v : ℂ,
      Tendsto H (𝓝[{z : ℂ | z.re<P.X i e.castSucc.succ z.im}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto H (𝓝[{z : ℂ | P.X i e.castSucc.succ z.im<z.re}]
        (cartPoint (P.X i e.castSucc.succ y) y)) (𝓝 v)) →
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
      (∀ t∈Ioo (lo i) (hi i), inv i e t∈(A j).support)) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i,
      lo i<α δ i ∧ α δ i<β δ i ∧ β δ i<hi i ∧
      (∀ e j, P.label i e=Sum.inl j →
        P.start δ i e=min (inv i e (α δ i)) (inv i e (β δ i)) ∧
        P.stop δ i e=max (inv i e (α δ i)) (inv i e (β δ i))) ∧
      (∀ y∈({α δ i,β δ i} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => H (cartPoint x y)/(cartPoint x y-pole)) volume (-T) T)) →
    (∀ j, FirstModeNativeSequenceBankPair stop circle kind κ HH j (Δ j) (Hplus j) (Hminus j)) →
    (∀ j, ∀ᵐ s ∂(volume : Measure ℝ).restrict (A j).support, ‖Δ j s‖ ≤ δJump) →
    (∀ j, AEStronglyMeasurable (Δ j) ((volume : Measure ℝ).restrict (A j).support)) →
    ((∀ j, IntegrableOn (G j) (A j).support volume) →
      D8StoppedSquareBandNativeCover (n:=n) P circle kind Hminus Δ pole k) →
    D8StoppedSquareBandReceipts P H circle kind Hminus Δ pole k := by
  intro A carrier H lo hi α β G trim localNative hPole hWall hLoc hNatOrd hAux hFrag hEvt
    hBanks hBound hMeas hCover
  have hI : ∀ j, IntegrableOn (G j) (A j).support volume :=
    firstMode_native_cauchy_integrable_off_augmented_carrier stop.E stop.N stop.R D C₁ b χ
      circle kind Hminus Δ hPole k (fun j => (hBanks j).2.1) hBound hMeas
  exact firstMode_square_band_receipts_from_actual_source_sequence κ hκ HH stop b C₁ χ D
    circle kind hCircle Hminus Hplus Δ Y T pole k P lb ub inv
    hPole hWall hLoc hNatOrd hAux hFrag hEvt (fun j => (hBanks j).2.2) (by
      have hc := hCover hI
      unfold D8StoppedSquareBandNativeCover at hc
      filter_upwards [hc] with δ hd
      refine Eq.trans ?_ hd
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      cases he : P.label i e <;> simp only [localNative,he] <;> rfl)

end
end Nuttall.DeficitII
