import Nuttall.DeficitIPhysicalCanonicalInverseReflection
import Nuttall.DeficitIAnalyticConjReflection
import Mathlib.Analysis.Analytic.Uniqueness

/-! Analytic uniqueness extends the actual reflected inverse
identity on the two already certified chart disks, with no new
choice of either chart or a rank-dependent radius. -/

namespace Nuttall.DeficitI

open Complex Filter Metric Set AnalyticEndpointChart EndpointPositivity PhaseGraphSlope
open scoped Topology ComplexConjugate
noncomputable section

set_option autoImplicit false

theorem physicalEndpointInverse_reflection_on_common_ball
    {A B : ℂ} {Fu Fl : ℂ → ℂ} {ru rl S dloU dhiU KU dloL dhiL KL : ℝ}
    (U : PhysicalEndpointInverseCertificate A Fu ru S dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate B Fl rl S dloL dhiL KL)
    (hS : 0 < S)
    (hnear : ∀ᶠ x : ℂ in 𝓝 (0:ℂ), L.Z (conj x) = conj (U.Z x)) :
    ∀ x ∈ ball (0:ℂ) S, L.Z (conj x) = conj (U.Z x) := by
  let D := ball (0:ℂ) S
  have hU : AnalyticOnNhd ℂ U.Z D :=
    fun x hx => U.analytic x (ball_subset_closedBall hx)
  have hL : AnalyticOnNhd ℂ L.Z D :=
    fun x hx => L.analytic x (ball_subset_closedBall hx)
  have hD : (conj : ℂ → ℂ) ⁻¹' D = D := by
    ext x
    change conj x ∈ ball (0:ℂ) S ↔ x ∈ ball (0:ℂ) S
    simp only [Metric.mem_ball,dist_zero_right,Complex.norm_conj]
  have hA := analyticOnNhd_conj_reflected (isOpen_ball : IsOpen D) hL
  rw [hD] at hA
  have hN : (fun x : ℂ => conj (L.Z (conj x))) =ᶠ[𝓝 (0:ℂ)] U.Z := by
    filter_upwards [hnear] with x hx
    change conj (L.Z (conj x)) = U.Z x
    rw [hx]
    simp
  have h0 : (0:ℂ) ∈ D := mem_ball_self hS
  have hConn : IsPreconnected D := (convex_ball (0:ℂ) S).isPreconnected
  have hEq := hA.eqOn_of_preconnected_of_eventuallyEq hU hConn h0 hN
  intro x hx
  have hx' : conj (L.Z (conj x)) = U.Z x := hEq hx
  simpa using congrArg (conj : ℂ → ℂ) hx'

/-- The canonical pair's existing local Schwarz reflection therefore
holds on the full open common inverse disk. -/
theorem physical_canonical_endpoint_inverse_height_reflection_on_common_ball
    {a b u h R eps ru rl S dloU dhiU KU dloL dhiL KL : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u) (hh : 0 ≤ h)
    (hR : 0 < R) (he : 0 ≤ eps) (hS : 0 < S) (hrl : 0 < rl) :
    let A := endpointPoint a b 1
    let C := 2*(A-(a:ℂ))
    let H := endpointH C (endpointFactor b 1) (fun ξ => phaseM u h R eps (A+ξ))
    let Am := endpointPoint a b (-1)
    let Cm := 2*(Am-(a:ℂ))
    let Hm := endpointH Cm (endpointFactor b (-1)) (fun ξ => phaseM u h R eps (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    ∀ (U : PhysicalEndpointInverseCertificate A (chartL H κ) ru S dloU dhiU KU)
      (L : PhysicalEndpointInverseCertificate Am (chartL Hm (-κ)) rl S dloL dhiL KL),
      (∀ x ∈ ball (0:ℂ) S, L.Z (conj x) = conj (U.Z x)) ∧
      (∀ᶠ x : ℂ in 𝓝 (0:ℂ), L.Z (conj x) = conj (U.Z x)) := by
  intro A C H Am Cm Hm κ U L
  obtain ⟨δ,hδ,_,hloc⟩ :=
    physical_canonical_endpoint_inverse_height_reflection ha hb hu hh hR he hS hS hrl U L
  have hnear : ∀ᶠ x : ℂ in 𝓝 (0:ℂ), L.Z (conj x) = conj (U.Z x) := by
    have hb₀ : ∀ᶠ x : ℂ in 𝓝 (0:ℂ), x ∈ ball (0:ℂ) δ := ball_mem_nhds 0 hδ
    filter_upwards [hb₀] with x hx
    exact hloc x hx
  exact ⟨physicalEndpointInverse_reflection_on_common_ball U L hS hnear,hnear⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalEndpointInverse_reflection_on_common_ball
#print axioms Nuttall.DeficitI.physical_canonical_endpoint_inverse_height_reflection_on_common_ball
