import Nuttall.DeficitIPhysicalEndpointChartReflectionNeighborhood
import Nuttall.DeficitIPhysicalEndpointInverseReflection
import Mathlib.Tactic

namespace Nuttall.DeficitI

open Complex Filter Metric Set PhaseGraphSlope EndpointPositivity AnalyticEndpointChart
open scoped Topology ComplexConjugate
noncomputable section

/-- The actual two canonical inverse certificates agree under
reflection on an open common parameter disk. Their radii and
derivative envelopes need not have been chosen equally. -/
theorem physical_canonical_endpoint_inverse_height_reflection
    {a b u h R eps ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h)
    (hR : 0 < R) (he : 0 ≤ eps) (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl) :
    let A := endpointPoint a b 1
    let C := 2*(A-(a:ℂ))
    let H := endpointH C (endpointFactor b 1) (fun ξ => phaseM u h R eps (A+ξ))
    let Am := endpointPoint a b (-1)
    let Cm := 2*(Am-(a:ℂ))
    let Hm := endpointH Cm (endpointFactor b (-1)) (fun ξ => phaseM u h R eps (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ (U : PhysicalEndpointInverseCertificate A (chartL H κ) ru su dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Am (chartL Hm (-κ)) rl sl dloL dhiL KL),
      ∃ δ > 0, δ ≤ min su sl ∧
        ∀ x ∈ ball (0:ℂ) δ, L.Z (conj x) = conj (U.Z x) := by
  intro A C H Am Cm Hm κ U L
  have hConj : Am = conj A := by apply Complex.ext <;> simp [A,Am,endpointPoint]
  have hc : ∀ᶠ x in 𝓝 (0:ℂ), chartL Hm (-κ) (conj x) = conj (chartL H κ x) :=
    physical_endpoint_chart_height_reflection_eventually ha hb hu hh hR he
  let L' : PhysicalEndpointInverseCertificate (conj A) (chartL Hm (-κ))
      rl sl dloL dhiL KL := hConj ▸ L
  have projectCast {X Y : ℂ} (hXY : X = Y) {G : ℂ → ℂ}
      (T : PhysicalEndpointInverseCertificate X G rl sl dloL dhiL KL) :
      ((hXY ▸ T : PhysicalEndpointInverseCertificate Y G rl sl dloL dhiL KL)).Z = T.Z := by
    cases hXY
    rfl
  have hZ (x : ℂ) : L'.Z x = L.Z x := congrFun (projectCast hConj L) x
  have hEv := physicalEndpointInverse_height_reflection_eventually U L' hsu hsl hrl hc
  have hEv' : ∀ᶠ x in 𝓝 (0:ℂ), L.Z (conj x) = conj (U.Z x) := by
    filter_upwards [hEv] with x hx
    exact (hZ (conj x)).symm.trans hx
  obtain ⟨δ,hδ,hmatch⟩ := Metric.eventually_nhds_iff_ball.mp hEv'
  refine ⟨min δ (min su sl), lt_min hδ (lt_min hsu hsl), min_le_right _ _, ?_⟩
  intro x hx
  exact hmatch x (ball_subset_ball (min_le_left _ _) hx)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_canonical_endpoint_inverse_height_reflection
