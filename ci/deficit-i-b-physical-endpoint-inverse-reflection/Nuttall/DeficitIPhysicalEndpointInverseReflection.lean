import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Mathlib.Analysis.Complex.Basic

namespace Nuttall.DeficitI

open Complex Filter Metric
open scoped Topology ComplexConjugate
noncomputable section

/-- Equality of the actual certified inverse charts wherever the
candidate reflected point remains in the lower chart and the two
forward formulas match. It is the certificate's left inverse that
rules out choosing a different branch. -/
theorem physicalEndpointInverse_height_reflection_at
    {A : ℂ} {Lu Ll : ℂ → ℂ}
    {ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (U : PhysicalEndpointInverseCertificate A Lu ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate (conj A) Ll rl sl dloL dhiL KL)
    {x : ℂ} (hxU : x ∈ closedBall (0:ℂ) su)
    (hxL : conj x ∈ closedBall (0:ℂ) sl)
    (hZL : conj (U.Z x) ∈ closedBall (conj A) rl)
    (hchart : Ll (conj (U.Z x-A)) = conj (Lu (U.Z x-A))) :
    L.Z (conj x) = conj (U.Z x) := by
  have hforward : Ll (conj (U.Z x)-conj A) = conj x := by
    rw [← map_sub, hchart, (U.right x hxU).2]
  have hm : Ll (conj (U.Z x)-conj A) ∈ closedBall (0:ℂ) sl := by
    rw [hforward]
    exact hxL
  have H := L.left (conj (U.Z x)) hZL hm
  rw [hforward] at H
  exact H

/-- Any two certificates for the exact reflected forward charts agree
after shrinking, independent of the original chart radii. -/
theorem physicalEndpointInverse_height_reflection_eventually
    {A : ℂ} {Lu Ll : ℂ → ℂ}
    {ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (U : PhysicalEndpointInverseCertificate A Lu ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate (conj A) Ll rl sl dloL dhiL KL)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hchart : ∀ᶠ w in 𝓝 (0:ℂ), Ll (conj w) = conj (Lu w)) :
    ∀ᶠ x in 𝓝 (0:ℂ), L.Z (conj x) = conj (U.Z x) := by
  have hz : (0:ℂ) ∈ closedBall (0:ℂ) su := by
    simpa using hsu.le
  have hU0 := (U.analytic 0 hz).continuousAt
  have hShift : ContinuousAt (fun x : ℂ => U.Z x-A) (0:ℂ) :=
    hU0.sub continuousAt_const
  have ht : Tendsto (fun x : ℂ => U.Z x-A) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa only [ContinuousAt, U.zero, sub_self] using hShift
  have hUevent : ∀ᶠ x in 𝓝 (0:ℂ), x ∈ ball (0:ℂ) (min su sl) :=
    ball_mem_nhds _ (lt_min hsu hsl)
  have hZevent : ∀ᶠ x in 𝓝 (0:ℂ), U.Z x-A ∈ ball (0:ℂ) rl :=
    ht.eventually (ball_mem_nhds _ hrl)
  filter_upwards [hUevent, hZevent, ht.eventually hchart] with x hxc hzc hc
  have hn : ‖x‖ < min su sl := by simpa [mem_ball,dist_eq_norm] using hxc
  have hxU : x ∈ closedBall (0:ℂ) su := by
    simpa [mem_closedBall,dist_eq_norm] using hn.le.trans (min_le_left su sl)
  have hxL : conj x ∈ closedBall (0:ℂ) sl := by
    simpa [mem_closedBall,dist_eq_norm,Complex.norm_conj] using
      hn.le.trans (min_le_right su sl)
  have hzL : conj (U.Z x) ∈ closedBall (conj A) rl := by
    have H : ‖U.Z x-A‖ < rl := by simpa [mem_ball,dist_eq_norm] using hzc
    simpa [mem_closedBall,dist_eq_norm,← map_sub,Complex.norm_conj] using H.le
  exact physicalEndpointInverse_height_reflection_at U L hxU hxL hzL hc

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalEndpointInverse_height_reflection_at
#print axioms Nuttall.DeficitI.physicalEndpointInverse_height_reflection_eventually
