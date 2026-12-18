import Nuttall.DeficitIIFirstModeAmbientCircleBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Two ordinary ambient bank limits give one local cap off the source,
including a boundary contact. The two sides need only cover the good
points eventually, not every point of the ambient domain. -/
theorem firstMode_local_norm_envelope_of_two_whole_side_limits
    {α V : Type*} [TopologicalSpace α] [NormedAddCommGroup V]
    {w : α} {L R good : Set α} {H : α → V} {A B : V}
    (hL : Tendsto H (𝓝[L] w) (𝓝 A))
    (hR : Tendsto H (𝓝[R] w) (𝓝 B))
    (hCover : ∀ᶠ z in 𝓝 w, z∈good → z∈L ∨ z∈R) :
    ∃ M ≥ 0, ∀ᶠ z in 𝓝 w, z∈good → ‖H z‖≤M := by
  let M := max (‖A‖+1) (‖B‖+1)
  have hAn : Iio (‖A‖+1)∈𝓝 ‖A‖ := Iio_mem_nhds (by linarith)
  have hBn : Iio (‖B‖+1)∈𝓝 ‖B‖ := Iio_mem_nhds (by linarith)
  have hl := eventually_nhdsWithin_iff.mp
    ((continuous_norm.continuousAt.tendsto.comp hL).eventually hAn)
  have hr := eventually_nhdsWithin_iff.mp
    ((continuous_norm.continuousAt.tendsto.comp hR).eventually hBn)
  refine ⟨M, le_trans (by positivity : 0≤‖A‖+1) (le_max_left _ _),?_⟩
  filter_upwards [hCover,hl,hr] with z hC hA hB hz
  rcases hC hz with hzL | hzR
  · exact (le_of_lt (hA hzL)).trans (le_max_left _ _)
  · exact (le_of_lt (hB hzR)).trans (le_max_right _ _)

end
end Nuttall.DeficitII
