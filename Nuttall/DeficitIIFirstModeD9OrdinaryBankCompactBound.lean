import Nuttall.DeficitIIFirstModeD9NativeRayBankLp
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric
open scoped Topology
noncomputable section

/-- Whole-side limits along one fixed physical side vary continuously
along the boundary. The hypothesis is stronger than convergence along
a chosen probe sequence; no uniformity of that sequence is assumed. -/
theorem firstMode_ordinary_bank_continuousOn_of_whole_side_limits
    {α β V : Type*} [TopologicalSpace α] [PseudoMetricSpace β] [PseudoMetricSpace V]
    {S : Set α} {U : Set β} {z : α → β} {H : β → V} {B : α → V}
    (hz : ContinuousOn z S)
    (hNB : ∀ t∈S, NeBot (𝓝[U] (z t)))
    (hLim : ∀ t∈S, Tendsto H (𝓝[U] (z t)) (𝓝 (B t))) :
    ContinuousOn B S := by
  intro t ht
  apply Metric.continuousWithinAt_iff'.mpr
  intro e he
  have he₂ : 0 < e/2 := half_pos he
  have h₀ : ∀ᶠ v in 𝓝[U] (z t), H v∈ball (B t) (e/2) :=
    (hLim t ht).eventually (ball_mem_nhds _ he₂)
  obtain ⟨δ,hδ,hSafe⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp h₀)
  have hZ : ∀ᶠ s in 𝓝[S] t, z s∈ball (z t) δ :=
    (hz t ht).eventually (ball_mem_nhds _ hδ)
  filter_upwards [hZ,self_mem_nhdsWithin] with s hzs hs
  haveI : NeBot (𝓝[U] (z s)) := hNB s hs
  have hB : ∀ᶠ v in 𝓝[U] (z s), H v∈closedBall (B t) (e/2) := by
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [isOpen_ball.mem_nhds hzs] with v hv hU
    exact ball_subset_closedBall (hSafe v hv hU)
  have hsB : B s ∈ closedBall (B t) (e/2) :=
    isClosed_closedBall.mem_of_tendsto (hLim s hs) hB
  exact (mem_closedBall.mp hsB).trans_lt (half_lt_self he)

/-- In particular, ordinary limits on a compact boundary panel give a
uniform norm bound for the actual bank, including its endpoint values. -/
theorem firstMode_ordinary_bank_norm_bound_of_whole_side_limits
    {α β V : Type*} [TopologicalSpace α] [PseudoMetricSpace β]
    [NormedAddCommGroup V]
    {S : Set α} {U : Set β} {z : α → β} {H : β → V} {B : α → V}
    (hS : IsCompact S) (hz : ContinuousOn z S)
    (hNB : ∀ t∈S, NeBot (𝓝[U] (z t)))
    (hLim : ∀ t∈S, Tendsto H (𝓝[U] (z t)) (𝓝 (B t))) :
    ∃ M : ℝ, 0≤M ∧ ∀ t∈S, ‖B t‖≤M := by
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn
    (firstMode_ordinary_bank_continuousOn_of_whole_side_limits hz hNB hLim)
  exact ⟨max M 0,le_max_right _ _,fun t ht => (hM t ht).trans (le_max_left _ _)⟩

end
end Nuttall.DeficitII
