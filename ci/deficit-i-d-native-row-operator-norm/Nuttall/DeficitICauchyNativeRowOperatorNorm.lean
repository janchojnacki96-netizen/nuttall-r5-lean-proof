import Nuttall.DeficitICauchyBoundaryEquation

/-! Lift the genuine assembled scalar operator norm to rows, using
Parseval over the physical Euclidean coordinates. No additional
block-count factor and no assumption about entry norms are needed. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Nuttall.DeficitI

theorem d8TraceRows_norm_sq_coordinate
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : D8TraceRows ι κ) :
    ‖f‖^2 = ∑ k, ‖d8TraceRowCoordinate f k‖^2 := by
  classical
  calc
    ‖f‖^2 = ∑ i, ‖f.ofLp i‖^2 := cauchyContourL2_norm_sq f
    _ = ∑ i, ∑ k : κ, ‖d8LpRowCoordinate volume k (f.ofLp i)‖^2 :=
      Finset.sum_congr rfl (fun i _ => d8LpRow_norm_sq (f.ofLp i))
    _ = ∑ k : κ, ∑ i, ‖d8LpRowCoordinate volume k (f.ofLp i)‖^2 := Finset.sum_comm
    _ = ∑ k, ‖d8TraceRowCoordinate f k‖^2 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (cauchyContourL2_norm_sq (d8TraceRowCoordinate f k)).symm

theorem d8TraceRowAssemble_norm_le_scalar
    {ι κ : Type*} [Fintype ι] [Fintype κ] (T : CauchyPaddedBlocks ι) :
    ‖d8TraceRowAssemble (κ := κ) T‖ ≤ ‖cauchyContourAssemble T‖ := by
  let D := d8TraceRowAssemble (κ := κ) T
  let C := cauchyContourAssemble T
  change ‖D‖ ≤ ‖C‖
  refine D.opNorm_le_bound (norm_nonneg C) (fun f => ?_)
  apply (sq_le_sq₀ (norm_nonneg (D f)) (mul_nonneg (norm_nonneg C) (norm_nonneg f))).mp
  calc
    ‖D f‖^2 = ∑ k, ‖d8TraceRowCoordinate (D f) k‖^2 := d8TraceRows_norm_sq_coordinate _
    _ = ∑ k, ‖C (d8TraceRowCoordinate f k)‖^2 := by
      simp only [D,C,d8TraceRowCoordinate_assemble]
    _ ≤ ∑ k, (‖C‖*‖d8TraceRowCoordinate f k‖)^2 :=
      Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm _) 2
    _ = (‖C‖*‖f‖)^2 := by
      simp_rw [mul_pow]
      rw [← Finset.mul_sum,← d8TraceRows_norm_sq_coordinate f]

end Nuttall.DeficitI
