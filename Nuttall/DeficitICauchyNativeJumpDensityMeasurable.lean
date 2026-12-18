import Nuttall.DeficitICauchyNativeJumpDensity

/-! Measurability of the physical jump density can be obtained from
the two actual factors separately: finite two-component row
multiplication is continuous for the chosen operator norm. -/

noncomputable section
open Complex Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator BigOperators

namespace Nuttall.DeficitI

theorem d8RowMul_continuous : Continuous (Function.uncurry d8RowMul) := by
  have hH (i : Fin 2) : Continuous (fun p : D8Row × D8JumpMatrix => p.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_fst
  have hΔ (i j : Fin 2) : Continuous (fun p : D8Row × D8JumpMatrix => p.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  change Continuous (fun p : D8Row × D8JumpMatrix =>
    WithLp.toLp 2 (fun j : Fin 2 => ∑ i : Fin 2, p.1 i*p.2 i j))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro j
  let f (i : Fin 2) : D8Row × D8JumpMatrix → ℂ :=
    (fun p => p.1 i) * (fun p => p.2 i j)
  have hf (i : Fin 2) : Continuous (f i) := (hH i).mul (hΔ i j)
  have hEq : (fun p : D8Row × D8JumpMatrix => ∑ i : Fin 2, p.1 i*p.2 i j) = f 0 + f 1 := by
    funext p
    simp only [f,Fin.sum_univ_two,Pi.add_apply,Pi.mul_apply]
  rw [hEq]
  exact (hf 0).add (hf 1)

theorem d8RowMul_aestronglyMeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H : α → D8Row} {Δ : α → D8JumpMatrix}
    (hH : AEStronglyMeasurable H μ) (hΔ : AEStronglyMeasurable Δ μ) :
    AEStronglyMeasurable (fun s => d8RowMul (H s) (Δ s)) μ :=
  d8RowMul_continuous.comp_aestronglyMeasurable₂ hH hΔ

theorem d8Exists_nativePaddedJumpDensity_of_factors
    {ι : Type*} [Fintype ι] (S : ι → Set ℝ) (hS : ∀ i, MeasurableSet (S i))
    (H : ι → ℝ → D8Row) (Δ : ι → ℝ → D8JumpMatrix) {δ : ℝ}
    (hH : ∀ i, MemLp (H i) 2 ((volume : Measure ℝ).restrict (S i)))
    (hΔ : ∀ i, ∀ᵐ s ∂volume.restrict (S i), ‖Δ i s‖ ≤ δ)
    (hΔMeas : ∀ i, AEStronglyMeasurable (Δ i) (volume.restrict (S i))) :
    ∃ g : D8TraceRows ι (Fin 2),
      (∀ i, (g.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (S i).indicator (fun s => d8RowMul (H i s) (Δ i s))) ∧
      (∀ i k, ((d8TraceRowCoordinate g k).ofLp i : ℝ → ℂ) =ᵐ[volume]
        (S i).indicator (fun s => (d8RowMul (H i s) (Δ i s)).ofLp k)) ∧
      (∀ i k, ∀ᵐ s ∂(volume : Measure ℝ), s ∉ S i →
        ((d8TraceRowCoordinate g k).ofLp i) s = 0) :=
  d8Exists_nativePaddedJumpDensity S hS H Δ hH hΔ
    (fun i => d8RowMul_aestronglyMeasurable (hH i).aestronglyMeasurable (hΔMeas i))

end Nuttall.DeficitI
