import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace Nuttall

open scoped Topology

/-- A finite-box anticorrelation bound survives a common limit of
the mass, event mass, statistic, and event statistic. The ratio
form requires positive event mass and positive total mass. -/
theorem schur_conditional_statistic_le_of_tendsto
    {α : Type*} {l : Filter α} [l.NeBot]
    {M E F FE : α → ℝ} {M₀ E₀ F₀ FE₀ : ℝ}
    (hM : Filter.Tendsto M l (𝓝 M₀)) (hE : Filter.Tendsto E l (𝓝 E₀))
    (hF : Filter.Tendsto F l (𝓝 F₀)) (hFE : Filter.Tendsto FE l (𝓝 FE₀))
    (hm : 0 < M₀) (he : 0 < E₀)
    (h : ∀ᶠ i in l, M i * FE i ≤ F i * E i) :
    FE₀/E₀ ≤ F₀/M₀ := by
  have H := le_of_tendsto_of_tendsto (hM.mul hFE) (hF.mul hE) h
  exact (div_le_div_iff₀ he hm).mpr (by simpa only [mul_comm M₀ FE₀] using H)

#print axioms schur_conditional_statistic_le_of_tendsto

end Nuttall
