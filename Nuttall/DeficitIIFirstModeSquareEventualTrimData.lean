import Nuttall.DeficitIIFirstModeSquareBandReceiptsFromSourceSequence
import Mathlib.Order.Filter.Finite

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

/-- All trimmed cap heights lie strictly in their own bands for the same
positive displacement. Attach the exact endpoints from the physical atlas
and the already established integrability of the two cap levels. -/
theorem firstMode_square_eventual_trim_data_of_physical_endpoints_and_caps
    (G : D10ActualStoppedContour)
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ) {carrier : Set ℂ}
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T carrier)
    (hY : StrictMono Y)
    (inv : ∀ i : Fin (n+1), Fin (P.m i) → ℝ → ℝ)
    (W : ℂ → ℂ) :
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i+δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i-δ
    (∀ δ i e j, P.label i e = Sum.inl j →
      P.start δ i e = min (inv i e (α δ i)) (inv i e (β δ i)) ∧
      P.stop δ i e = max (inv i e (α δ i)) (inv i e (β δ i))) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i,
      ∀ y ∈ ({α δ i,β δ i} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => W (cartPoint x y)) volume (-T) T) →
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i,
      lo i < α δ i ∧ α δ i < β δ i ∧ β δ i < hi i ∧
      (∀ e j, P.label i e = Sum.inl j →
        P.start δ i e = min (inv i e (α δ i)) (inv i e (β δ i)) ∧
        P.stop δ i e = max (inv i e (α δ i)) (inv i e (β δ i))) ∧
      (∀ y ∈ ({α δ i,β δ i} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => W (cartPoint x y)) volume (-T) T) := by
  intro lo hi α β hEnds hCap
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1), δ < (hi i-lo i)/2 := by
    apply Filter.eventually_all.2
    intro i
    have hh : lo i < hi i := hY (by change (i : ℕ) < i.val+1; omega)
    have hpos : 0 < (hi i-lo i)/2 := by linarith only [hh]
    have he : ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), δ < (hi i-lo i)/2 := Iio_mem_nhds hpos
    exact he.filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [hSmall,hPos,hCap] with δ hs hp hc i
  have ha := hs i
  refine ⟨?_,?_,?_,hEnds δ i,hc i⟩
  · dsimp [α]; linarith only [hp]
  · dsimp [α,β]; linarith only [ha]
  · dsimp [β]; linarith only [hp]

end
end Nuttall.DeficitII
