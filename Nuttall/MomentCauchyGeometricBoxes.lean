import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace Nuttall

open scoped BigOperators Topology
open Filter

/-- An exponent box in the Cauchy identity is a finite product of
geometric sums. This part is independent of the tableau bijection. -/
theorem cauchy_box_geometric {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring K]
    (z : ι → K) (N : ℕ) :
    (∑ e : ι → Fin N, ∏ i, z i ^ (e i).val) =
      ∏ i, ∑ k : Fin N, z i ^ k.val := by
  classical
  exact (Fintype.prod_sum (fun i (k : Fin N) => z i ^ k.val)).symm

/-- Complex exponent boxes converge to the product of the exact
Cauchy factors. The norm restriction is imposed factor by factor. -/
theorem tendsto_cauchy_geometric_boxes {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [NormedField K] [CompleteSpace K] (z : ι → K) (hz : ∀ i, ‖z i‖ < 1) :
    Tendsto (fun N : ℕ => ∑ e : ι → Fin N, ∏ i, z i ^ (e i).val) atTop
      (𝓝 (∏ i, (1-z i)⁻¹)) := by
  classical
  simp_rw [cauchy_box_geometric]
  refine tendsto_finsetProd Finset.univ (fun i _ => ?_)
  simpa only [Fin.sum_univ_eq_sum_range] using
    (hasSum_geometric_of_norm_lt_one (hz i)).tendsto_sum_nat

/-- On nonnegative factors each finite exponent box already lies
below the total product, giving the needed absolute majorant. -/
theorem cauchy_geometric_box_le {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℝ)
    (hz₀ : ∀ i, 0≤z i) (hz₁ : ∀ i, z i<1) (N : ℕ) :
    (∑ e : ι → Fin N, ∏ i, z i ^ (e i).val) ≤ ∏ i, (1-z i)⁻¹ := by
  classical
  rw [cauchy_box_geometric]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · exact Finset.sum_nonneg (fun k _ => pow_nonneg (hz₀ i) k.val)
  · rw [Fin.sum_univ_eq_sum_range]
    have H := hasSum_geometric_of_lt_one (hz₀ i) (hz₁ i)
    rw [← H.tsum_eq]
    exact H.summable.sum_le_tsum _ (fun k _ => pow_nonneg (hz₀ i) k)

#print axioms tendsto_cauchy_geometric_boxes
#print axioms cauchy_geometric_box_le

end Nuttall
