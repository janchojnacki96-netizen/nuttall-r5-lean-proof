import Nuttall.SectorProductLowerBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group

namespace Nuttall

open Complex Filter
open scoped BigOperators Topology

/-- On the far-index product the finite exponential lower bound
passes to the limit under absolute summability. -/
theorem far_tprod_norm_ge_of_small_ratio {ι : Type*}
    (w : ι → ℂ) (z : ℂ)
    (hs : Summable (fun i => ‖(w i)⁻¹‖)) (hfar : ∀ i, ‖z/w i‖≤1/2) :
    Real.exp (-2*‖z‖*(∑' i, ‖(w i)⁻¹‖)) ≤ ‖∏' i,(1-z/w i)‖ := by
  classical
  have he (i : ι) : ‖z/w i‖ = ‖z‖*‖(w i)⁻¹‖ := by
    rw [div_eq_mul_inv,norm_mul]
  have hS : Summable (fun i => ‖z/w i‖) := by
    simpa only [he] using hs.mul_left ‖z‖
  have hM : Multipliable (fun i => 1-z/w i) := by
    simpa only [sub_eq_add_neg] using
      multipliable_one_add_of_summable (f:=fun i => -(z/w i))
        (by simpa only [norm_neg] using hS)
  have hT : Tendsto (fun s : Finset ι => ‖∏ i ∈ s,(1-z/w i)‖)
      atTop (𝓝 ‖∏' i,(1-z/w i)‖) :=
    continuous_norm.continuousAt.tendsto.comp hM.hasProd
  apply ge_of_tendsto hT
  filter_upwards with s
  refine (Real.exp_le_exp.mpr ?_).trans (far_product_norm_ge_of_small_ratio s w z (fun i _ => hfar i))
  have H := hS.sum_le_tsum s (fun i _ => norm_nonneg _)
  have htsum : (∑' i,‖z/w i‖) = ‖z‖*(∑' i,‖(w i)⁻¹‖) := by
    simp only [he,tsum_mul_left]
  rw [htsum] at H
  linarith only [H]

/-- Every monotone exhaustion leaves a reciprocal mass tending to
zero. Consequently the far-product logarithmic loss is o(R);
no quantitative asymptotic for the far mass is needed. -/
theorem tendsto_reciprocal_tail_zero_of_exhaustion {ι : Type*}
    (w : ι → ℂ) (S : ℕ → Finset ι) (hS : Monotone S)
    (hcover : ∀ i, ∃ n, i∈S n) :
    Tendsto (fun n => ∑' i : {i // i∉S n}, ‖(w i.val)⁻¹‖)
      atTop (𝓝 (0:ℝ)) :=
  (tendsto_tsum_compl_atTop_zero (fun i => ‖(w i)⁻¹‖)).comp
    (hS.tendsto_atTop_finset hcover)

#print axioms far_tprod_norm_ge_of_small_ratio
#print axioms tendsto_reciprocal_tail_zero_of_exhaustion

end Nuttall
