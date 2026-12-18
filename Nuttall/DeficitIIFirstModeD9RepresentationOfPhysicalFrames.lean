import Nuttall.DeficitIIFirstModeRepresentationOfPhysicalFrames
import Nuttall.DeficitIIFirstModeAugmentedD9Data

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval BigOperators Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Use the D9 jump budget as the actual uniform coefficient
bound in square exhaustion. The matrix and Cauchy identity use
the same native data, not two separately chosen jumps. -/
theorem firstMode_d9_representation_of_physical_square_frames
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
    ∀ (pole : ℂ) (k : Fin 2),
    let H := fun z => (HH z).ofLp k
    let W := fun w => H w/(w-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) +
       (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) +
       (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    pole∉carrier →
    Tendsto outer atTop (𝓝 0) →
    (∀ j, FirstModeNativeSequenceBankPair stop B₉.circle B₉.kind B₉.κ HH j
      (B₉.Δ j) (B₉.Hplus j) (B₉.Hminus j)) →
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
    (HH pole).ofLp k =
      ∑ j, ∫ s in (firstModeNativeSource stop j).support,
        (cauchyArcCauchyScale (d10StoppedOrientation B₉.circle B₉.kind j : ℂ) *
          ((firstModeNativeSource stop j).tangent s/((firstModeNativeSource stop j).point s-pole))) *
          (d8RowMul (B₉.Hminus j s) (B₉.Δ j s)).ofLp k := by
  intro carrier B₉ pole k H W outer hPole hOuter hBanks hFrame hWall hAnal hLocal
  obtain ⟨B,hBound⟩ := B₉.jump_bound
  exact firstMode_hRep_of_physical_square_frames B₉.κ B₉.hκ HH stop b C₁ χ D
    B₉.circle B₉.kind B₉.hCircle B₉.Hminus B₉.Hplus B₉.Δ marks h0 pole k
    hPole hOuter hBanks hBound B₉.hMeas hFrame hWall hAnal hLocal

end
end Nuttall.DeficitII
