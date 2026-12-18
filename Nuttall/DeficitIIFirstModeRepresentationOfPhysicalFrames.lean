import Nuttall.DeficitIIFirstModeGrowingSquaresOfWholeBanks
import Nuttall.DeficitIIFirstModePhysicalSquareFrame

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Produce the Cauchy identity from stable physical square frames.
Only local edge data and the common native boundary input remain. -/
theorem firstMode_hRep_of_physical_square_frames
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
    {δJump : ℝ} (marks : Finset ℝ) (h0 : (0:ℝ) ∈ marks)
    (pole : ℂ) (k : Fin 2) :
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
      Nonempty (FirstModePhysicalSquareFrame stop D C₁ b χ marks pole T)) →
    (∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    (∀ w, w.im ≠ 0 → w∉carrier → AnalyticAt ℂ H w) →
    (∀ T : ℝ, ∀ F : FirstModePhysicalSquareFrame stop D C₁ b χ marks pole T,
    let P := F.P
    let Y := F.Y
    let lo := fun i : Fin (marks.card+1) => Y i.castSucc
    let hi := fun i : Fin (marks.card+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (marks.card+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (marks.card+1)) => hi i-δ
    let cap := fun t => graphHorizontal W t (-T) T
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
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, ∀ t ∈ ({α δ i,β δ i} : Set ℝ),
      IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T) ∧
    (∀ i : Fin (marks.card+1), Tendsto (fun δ : ℝ => cap (α δ i))
      (𝓝[>] (0:ℝ)) (𝓝 (cap (lo i)))) ∧
    (∀ i : Fin (marks.card+1), Tendsto (fun δ : ℝ => cap (β δ i))
      (𝓝[>] (0:ℝ)) (𝓝 (cap (hi i)))) ) →
    H pole = ∑ j, ∫ s in (A j).support, G j s := by
  intro A carrier H y W G outer hPole hOuter hBanks hBound hMeas hFrame hWall hAnal hLocal
  apply firstMode_hRep_of_growing_squares_with_whole_banks κ hκ HH stop b C₁ χ D
    circle kind hCircle Hminus Hplus Δ pole k hPole hOuter hBanks hBound hMeas
  filter_upwards [hFrame,hWall] with T ht hWT
  obtain ⟨F⟩ := ht
  obtain ⟨hn,ha,hCap,hLo,hHi⟩ := hLocal T F
  have hAn (i : Fin (marks.card+1)) (w : ℂ) (hw : w.im∈Ioo (F.Y i.castSucc) (F.Y i.succ))
      (hoff : w∉carrier) : AnalyticAt ℂ H w :=
    hAnal w (fun he => F.regular i _ hw (he.symm ▸ h0)) hoff
  refine ⟨F.pos,F.poleIm,F.poleRe,marks.card,F.Y,F.bot,F.top,F.sorted,F.poleY,
    F.P,F.lb,F.ub,F.inv,hWT,hAn,hn,ha,?_,F.trim,hCap,
    F.nativeCover circle kind Hminus Δ k,F.hit_finite,hLo,hHi⟩
  intro i e j hij
  obtain ⟨hm,hj,hc,hi,hs⟩ := F.fragment i e j hij
  exact ⟨hm,hj,hc,hi,fun t ht => (hs t ht).1⟩

end
end Nuttall.DeficitII
