import Nuttall.DeficitICauchyActualParallelNormalBanks
import Nuttall.DeficitICauchyEndpointAngularProfileProbes

namespace Nuttall.DeficitII
open Complex Set Filter Metric Nuttall.DeficitI LensEndpointAngles LensPhysicalOrientation
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- On the exact native parallel piece the labelled strip samples select the
same branches in the full endpoint angular selector. -/
theorem firstMode_actual_parallel_angular_sample_labels
    {A : ℂ} {L : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ stop s : ℝ}
    (D : PhysicalEndpointInverseCertificate A L R S dlo dhi K) (tip right : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hSmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hStop : 2*(C₁*ρ) ≤ stop) (hS : stop < S)
    (hF : AnalyticOnNhd ℂ L (ball (0:ℂ) R)) :
    let bank := endpointLensUpper tip right
    let d := C₁*ρ
    let vv := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ bank
    let W := cauchyCurveArclengthParam (fun t => D.Z (lensTransition ρ c₁ C₁ bank t))
      vv (2*d) (d/2) S
    let V := cauchyCurveArclengthTangent vv (2*d) (d/2) S
    let σ : ℝ := if tip then -1 else 1
    let Z (τ t : ℝ) := L (openedLipPhysicalNormal (W s) (V s) (σ*τ) t-A)
    s ∈ Ioo 0 (cauchyCurveArclength vv (2*d) stop) →
      (∀ᶠ t in 𝓝[>] (0:ℝ),
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ c₁ C₁) (Z 1 t) =
          (if right then some false else none)) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ c₁ C₁) (Z (-1) t) =
          (if right then none else some true)) := by
  intro bank d vv W V σ Z hs
  obtain ⟨hr,hChart,_,hDer,_,_⟩ :=
    D.parallel_arclength_chart_vector bank hρ hc hC hSmall hdlo hdhi hStop hS hF (s:=s) hs
  obtain ⟨hNorm,hRe,hIm⟩ := endpointProfile_horizontal_point_strict_guards hρ hc hSmall hr bank hChart
  have hSwap (τ : ℝ) :
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ c₁ C₁) (Z τ t) =
          endpointHorizontalStripRegion tip (c₁*ρ) (Z τ t) := by
    have hT : Tendsto (Z τ) (𝓝[>] (0:ℝ)) (𝓝 (L (W s-A))) :=
      hDer.continuousAt.tendsto.comp (openedLipPhysicalNormal_tendsto (W s) (V s) (σ*τ))
    have hN := (continuous_norm.tendsto _).comp hT
    have hX := (Complex.continuous_re.tendsto _).comp hT
    have hY := (Complex.continuous_im.tendsto _).comp hT
    filter_upwards [hN.eventually (Ioi_mem_nhds hNorm),hX.eventually (Iio_mem_nhds hRe),
      hY.eventually (isOpen_compl_singleton.mem_nhds hIm)] with t ht hx hy
    exact endpointTwoLipAngularRegion_profile_horizontal hρ hc hSmall tip ht.le hx hy
  obtain ⟨hP,hM⟩ :=
    D.actual_parallel_model_normal_signed_banks tip right hρ hc hC hSmall hdlo hdhi hStop hS hF (s:=s) hs
  constructor
  · filter_upwards [hSwap 1,hP] with t he hl
    exact he.trans hl
  · filter_upwards [hSwap (-1),hM] with t he hl
    exact he.trans hl

end
end Nuttall.DeficitII
