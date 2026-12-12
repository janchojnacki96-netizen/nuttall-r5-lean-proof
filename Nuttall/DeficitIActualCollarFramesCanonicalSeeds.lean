import Nuttall.DeficitICauchyLensEndpointAssembly
import Nuttall.DeficitIPhysicalCanonicalInverseReflection

namespace Nuttall.DeficitI
open Complex Filter Metric Set EndpointPositivity PhaseGraphSlope AnalyticEndpointChart
open scoped Topology ComplexConjugate
noncomputable section

/-- The physical collar assembly already fixes both endpoint charts
to the corresponding actual inverse certificates (same hZU/hZL as
actual indexed collar incidences). Export the two exact near-zero
consequences, with no separate inverse choice. -/
theorem actual_collar_frames_canonical_inverse_seeds
    {a b u h R ε ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (E : Bool → CauchyLensEndpointAssemblyData)
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 ≤ ε) (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl) :
    let A := endpointPoint a b 1
    let H := endpointH (2*(A-(a:ℂ))) (endpointFactor b 1) (fun ξ => phaseM u h R ε (A+ξ))
    let Am := endpointPoint a b (-1)
    let Hm := endpointH (2*(Am-(a:ℂ))) (endpointFactor b (-1)) (fun ξ => phaseM u h R ε (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ (U : PhysicalEndpointInverseCertificate A (chartL H κ) ru su dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Am (chartL Hm (-κ)) rl sl dloL dhiL KL),
      (E true).chart.Z = U.Z → (E false).chart.Z = L.Z →
      (∀ᶠ z in 𝓝 (0:ℂ), chartL H κ ((E true).chart.Z z-A)=z) ∧
        (∀ᶠ z in 𝓝 (0:ℂ), (E false).chart.Z z=conj ((E true).chart.Z (conj z))) := by
  intro A H Am Hm κ U L hZU hZL
  constructor
  · filter_upwards [Metric.ball_mem_nhds (0:ℂ) hsu] with z hz
    rw [hZU]
    exact (U.right z (ball_subset_closedBall hz)).2
  · obtain ⟨δ,hδ,_,hReflection⟩ :=
      physical_canonical_endpoint_inverse_height_reflection ha hb hu hh hR he hsu hsl hrl U L
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδ] with z hz
    have hz' : conj z∈ball (0:ℂ) δ := by
      rw [mem_ball,dist_zero_right,norm_conj]
      simpa only [mem_ball,dist_zero_right] using hz
    rw [hZU,hZL]
    simpa only [conj_conj] using hReflection (conj z) hz'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_collar_frames_canonical_inverse_seeds
