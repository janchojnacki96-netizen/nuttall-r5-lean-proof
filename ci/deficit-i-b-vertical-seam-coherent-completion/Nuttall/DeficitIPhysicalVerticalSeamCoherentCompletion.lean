import Nuttall.DeficitIPhysicalUpperExitHAnalyticBridge
import Mathlib.Topology.ExtendFrom

/-! A single completion across a regular vertical segment, obtained
from the off-seam row. Individual seam values are not taken as a
continuity theorem: continuous extension uses limits at every point of
the same open box and density of the deleted complement. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology Matrix
noncomputable section

theorem vertical_seam_offside_dense_in_open
    {a : ℝ} {U : Set ℂ} (hU : IsOpen U) :
    U ⊆ closure (U ∩ {z : ℂ | z.re≠a}) := by
  intro w hw
  by_cases h : w.re≠a
  · exact subset_closure ⟨hw,h⟩
  have hwA : w.re=a := not_ne_iff.mp h
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU w hw
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let e := min ε ρ/2
  have he : 0 < e := half_pos (lt_min hε hρ)
  have hmin : e < min ε ρ := half_lt_self (lt_min hε hρ)
  have hDist : dist (w+(e:ℂ)) w = e := by
    rw [dist_eq_norm]
    rw [show w+(e:ℂ)-w = (e:ℂ) by ring,Complex.norm_real,Real.norm_of_nonneg he.le]
  have hOff : (w+(e:ℂ)).re≠a := by
    rw [Complex.add_re,Complex.ofReal_re,hwA]
    linarith
  have hMem : w+(e:ℂ) ∈ U := hball (by
    rw [mem_ball,hDist]
    exact hmin.trans_le (min_le_right _ _))
  exact ⟨w+(e:ℂ),⟨hMem,hOff⟩,by
    rw [dist_comm,hDist]
    exact hmin.trans_le (min_le_left _ _)⟩

theorem continuous_open_vertical_seam_completion
    {E : Type*} [TopologicalSpace E] [T2Space E] [RegularSpace E]
    {a : ℝ} {U : Set ℂ} {raw : ℂ → E} (hU : IsOpen U)
    (hOff : ContinuousOn raw (U ∩ {z : ℂ | z.re≠a}))
    (hSeam : ∀ z ∈ U, z.re=a →
      ∃ H : ℂ → E, ContinuousAt H z ∧
        ∀ᶠ w in 𝓝 z, w.re≠a → H w=raw w) :
    ∃ H : ℂ → E, ContinuousOn H U ∧ EqOn H raw (U ∩ {z : ℂ | z.re≠a}) := by
  let S := U ∩ {z : ℂ | z.re≠a}
  have hLimits (z : ℂ) (hz : z∈U) : ∃ x, Tendsto raw (𝓝[S] z) (𝓝 x) := by
    by_cases hzA : z.re=a
    · obtain ⟨H,hH,hEq⟩ := hSeam z hz hzA
      have hH' : Tendsto H (𝓝 z) (𝓝 (H z)) := hH
      have hE : H =ᶠ[𝓝[S] z] raw := by
        filter_upwards [hEq.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w he hw
        exact he hw.2
      exact ⟨H z,(hH'.mono_left nhdsWithin_le_nhds).congr' hE⟩
    · exact ⟨raw z,hOff z ⟨hz,hzA⟩⟩
  refine ⟨extendFrom S raw,continuousOn_extendFrom (vertical_seam_offside_dense_in_open hU) hLimits,?_⟩
  exact fun z hz => extendFrom_extends hOff z hz

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.vertical_seam_offside_dense_in_open
#print axioms Nuttall.DeficitI.continuous_open_vertical_seam_completion
