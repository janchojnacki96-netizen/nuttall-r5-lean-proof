import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Interior coverage for the actual upper endpoint inverse chart.
This is a full physical neighborhood, not just two rotational approaches.
The conclusion stays in the lower-right sector around the true outgoing
regular point on the vertical. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology
noncomputable section

theorem physical_upper_inverse_covers_regular_lowerRight_neighborhood
    {A w₀ l₀ : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (hl : l₀ ∈ ball (0:ℂ) s) (hRe : 0 < l₀.re) (hIm : l₀.im < 0)
    (hw : D.Z l₀ = w₀) (hL : ContinuousAt L (w₀-A)) :
    let chart := fun w => L (w-A)
    (∀ᶠ w in 𝓝 w₀, w ∈ ball A r ∧ chart w ∈ ball (0:ℂ) s ∧
      0 < (chart w).re ∧ (chart w).im < 0 ∧ D.Z (chart w) = w) ∧
    Tendsto chart (𝓝 w₀) (𝓝 l₀) := by
  intro chart
  obtain ⟨hBall,hBack⟩ := D.right l₀ (ball_subset_closedBall hl)
  rw [hw] at hBall hBack
  have h₀ : chart w₀ = l₀ := hBack
  have hSub : Tendsto (fun w : ℂ => w-A) (𝓝 w₀) (𝓝 (w₀-A)) :=
    continuousAt_id.sub continuousAt_const
  have hLC : Tendsto L (𝓝 (w₀-A)) (𝓝 (L (w₀-A))) := hL
  have hChart : Tendsto chart (𝓝 w₀) (𝓝 l₀) := by
    rw [← h₀]
    exact hLC.comp hSub
  have hWB : ∀ᶠ w in 𝓝 w₀, w ∈ ball A r := isOpen_ball.mem_nhds hBall
  have hLB : ∀ᶠ w in 𝓝 w₀, chart w ∈ ball (0:ℂ) s :=
    hChart.eventually (isOpen_ball.mem_nhds hl)
  have hReT : Tendsto Complex.re (𝓝 l₀) (𝓝 l₀.re) := Complex.continuous_re.continuousAt
  have hImT : Tendsto Complex.im (𝓝 l₀) (𝓝 l₀.im) := Complex.continuous_im.continuousAt
  have hReN := (hReT.comp hChart).eventually (Ioi_mem_nhds hRe)
  have hImN := (hImT.comp hChart).eventually (Iio_mem_nhds hIm)
  refine ⟨?_,hChart⟩
  filter_upwards [hWB,hLB,hReN,hImN] with w hwB hlB hr hi
  exact ⟨hwB,hlB,hr,hi,D.left w (ball_subset_closedBall hwB) (ball_subset_closedBall hlB)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_inverse_covers_regular_lowerRight_neighborhood
