import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.Filter.AtTopBot.Finset

namespace Nuttall

open Filter Set
open scoped BigOperators Topology

/-- An absolutely summable family of linear coefficients gives the
same locally uniform limit along any monotone finite exhaustion.
The result includes compact neighborhoods containing product zeros. -/
theorem tendstoLocallyUniformlyOn_linearFactorProduct
    {α : Type*} [DecidableEq α] (c : α → ℂ) (hc : Summable (fun i => ‖c i‖))
    (S : ℕ → Finset α) (hS : Monotone S) (hcover : ∀ i, ∃ n, i ∈ S n) :
    TendstoLocallyUniformlyOn (fun n (z : ℂ) => ∏ i ∈ S n, (1+c i*z))
      (fun z => ∏' i, (1+c i*z)) atTop univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (id : ℂ → ℂ) K)
  have hu : Summable (fun i => ‖c i‖ * R) := hc.mul_right R
  have hb : ∀ᶠ i in cofinite, ∀ z ∈ K, ‖c i*z‖ ≤ ‖c i‖*R :=
    Eventually.of_forall (fun i z hz => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _))
  have H := (hu.hasProdUniformlyOn_one_add hK hb (fun i => by fun_prop)).tendstoUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε hε
  exact (hS.tendsto_atTop_finset hcover).eventually (H ε hε)

#print axioms tendstoLocallyUniformlyOn_linearFactorProduct

end Nuttall
