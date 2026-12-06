import Nuttall.UpperToeplitzConvolution
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Ring.Real

namespace Nuttall

open Filter Matrix
open scoped Topology

/-- Coefficientwise convergence is sufficient for convergence of a
fixed ordered minor. No assertion about a particular infinite product
is used in this lemma. -/
theorem sectorToeplitzMinor_tendsto {m n : ℕ} {a : ℕ → ℕ → ℝ} {aLimit : ℕ → ℝ}
    (h : ∀ j, Tendsto (fun k => a k j) atTop (𝓝 (aLimit j)))
    (row col : Fin n → Fin m) :
    Tendsto (fun k => ((upperToeplitz m (a k)).submatrix row col).det) atTop
      (𝓝 (((upperToeplitz m aLimit).submatrix row col).det)) := by
  have HD : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
    (continuous_id : Continuous (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)).matrix_det
  refine HD.continuousAt.tendsto.comp ?_
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.submatrix_apply,upperToeplitz,Matrix.of_apply]
  by_cases H : row i≤col j
  · simpa only [if_pos H] using h ((col j).val-(row i).val)
  · simpa only [if_neg H] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

/-- A strict lower bound from a single prescribed factor path persists
under coefficientwise limits, provided it is uniform in the truncation. -/
theorem sectorToeplitzMinor_pos_of_uniform_bound {m n : ℕ} {a : ℕ → ℕ → ℝ}
    {aLimit : ℕ → ℝ} {c : ℝ} (hc : 0<c)
    (h : ∀ j, Tendsto (fun k => a k j) atTop (𝓝 (aLimit j)))
    (row col : Fin n → Fin m)
    (H : ∀ᶠ k in atTop, c≤((upperToeplitz m (a k)).submatrix row col).det) :
    0 < ((upperToeplitz m aLimit).submatrix row col).det := by
  have HB := ge_of_tendsto (sectorToeplitzMinor_tendsto h row col) H
  exact hc.trans_le HB

#print axioms sectorToeplitzMinor_pos_of_uniform_bound

end Nuttall
