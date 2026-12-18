import Nuttall.DeficitIIFirstModeD9RepresentationOfPhysicalFrames
import Nuttall.DeficitIIFirstModeD9OwnSequenceBankPair

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Produce the literal D9 representation on the whole allowed
evaluation set. The native sequence pair is reconstructed from
D9 itself, so no additional compatibility hypothesis is needed. -/
theorem firstMode_d9_literal_representation_of_physical_square_frames
    (HH : ℂ → D8Row) (stop : D10ActualStoppedContour)
    (b C₁ : ℝ) (χ : ℝ → ℝ)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (marks : Finset ℝ) (h0 : (0:ℝ) ∈ marks)
    {q ρ : ℝ} :
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D C₁ b χ j
    ∀ B₉ : FirstModeAugmentedD9Data stop q ρ
      (carrier ∪ Complex.im ⁻¹' (marks : Set ℝ)) HH,
    (∀ (pole : ℂ), pole ∉ carrier ∪ Complex.im ⁻¹' (marks : Set ℝ) → ∀ (k : Fin 2),
    let H := fun z => (HH z).ofLp k
    let W := fun w => H w/(w-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) +
       (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) +
       (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    Tendsto outer atTop (𝓝 0) ∧
    (∀ᶠ T : ℝ in atTop,
      Nonempty (FirstModePhysicalSquareFrame stop D C₁ b χ marks pole T)) ∧
    (∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) ∧
    (∀ w, w.im ≠ 0 → w∉carrier → AnalyticAt ℂ H w) ∧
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
      (𝓝[>] (0:ℝ)) (𝓝 (cap (hi i)))) )) →
    B₉.LiteralRepresentation := by
  intro carrier B₉ hPhysical k pole hOff
  obtain ⟨hOuter,hFrame,hWall,hAnal,hLocal⟩ := hPhysical pole hOff k
  exact firstMode_d9_representation_of_physical_square_frames HH stop b C₁ χ D marks h0
    B₉ pole k (fun h => hOff (Or.inl h)) hOuter B₉.sequence_bank_pair hFrame hWall hAnal hLocal

end
end Nuttall.DeficitII
