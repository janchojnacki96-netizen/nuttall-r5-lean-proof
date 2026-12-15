import Nuttall.DeficitIIFirstModePhysicalObliqueAnchors
import Nuttall.DeficitIISignedGluedCutReflection

namespace Nuttall.DeficitII
open Complex Filter Metric Set Nuttall.DeficitI EndpointPositivity PhaseGraphSlope AnalyticEndpointChart
open scoped Topology ComplexConjugate
noncomputable section

/-- Feed B193 from the existing signed endpoint certificates, not by
assuming independent inverse or reflection identities for the stop.
The only atlas identification is equality of its two chart maps to the
certificate maps at the same tips. -/
theorem firstMode_signed_oblique_anchors_of_certified_atlas
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    (E : Bool → CauchyLensEndpointAssemblyData)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hER : ∀ tip, 0 < (E tip).chart.R)
    (hTip : (E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (E true).chart.Z =ᶠ[𝓝 (0:ℂ)] U.Z)
    (hL : (E false).chart.Z =ᶠ[𝓝 (0:ℂ)] L.Z) :
    ∀ tip k : Bool, ∃ t : ℝ, t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity k t).im≠0 := by
  let κ : ℂ := (Real.pi:ℂ)*I
  have he1 : e ≤ 1 := by linarith only [heSmall]
  have hκ : Complex.exp (-κ) = -1 := by
    simpa [κ, neg_mul] using Complex.exp_neg_pi_mul_I
  have hA : endpointPoint S.a S.b (-1) = conj (endpointPoint S.a S.b 1) := by
    apply Complex.ext <;> simp [endpointPoint]
  have hCast {A B : ℂ} (h : A = B) {F : ℂ → ℂ}
      (D : PhysicalEndpointInverseCertificate A F rl sl dloL dhiL KL) :
      ((h ▸ D : PhysicalEndpointInverseCertificate B F rl sl dloL dhiL KL)).Z = D.Z := by
    cases h
    rfl
  let L' : PhysicalEndpointInverseCertificate (conj (endpointPoint S.a S.b 1))
      (d66Chart S (-1)) rl sl dloL dhiL KL := hA ▸ L
  have hNear := physicalEndpointInverse_height_reflection_eventually
    U L' hsu hsl hrl (d66_signed_forward_reflection S he he1 hbudget)
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using Complex.continuous_conj.continuousAt (x := (0:ℂ))
  have hReflection : ∀ᶠ z in 𝓝 (0:ℂ),
      (E false).chart.Z z = conj ((E true).chart.Z (conj z)) := by
    have hZEq : L'.Z = L.Z := hCast hA L
    filter_upwards [hL, hc.eventually hU, hc.eventually hNear] with z h₁ h₂ h₃
    change (E true).chart.Z (conj z) = U.Z (conj z) at h₂
    change L'.Z (conj (conj z)) = conj (U.Z (conj z)) at h₃
    rw [Complex.conj_conj,hZEq] at h₃
    exact h₁.trans (h₃.trans (congrArg (conj : ℂ → ℂ) h₂.symm))
  refine firstMode_signed_oblique_anchors_of_saddle S E he heSmall hbudget hER hTip
    hκ ?_ hReflection
  dsimp only
  filter_upwards [hU, ball_mem_nhds (0:ℂ) hsu] with z hz hball
  rw [hTip,hz]
  have hC : (2 : ℂ)*(endpointPoint S.a S.b 1-(S.a:ℂ)) = 2*I*(S.b:ℂ) := by
    apply Complex.ext <;> simp [endpointPoint,Complex.mul_re,Complex.mul_im]
  have hh := (U.right z (ball_subset_closedBall hball)).2
  simpa only [d66Chart,d66H,Complex.ofReal_one,one_mul,hC,κ] using hh

end
end Nuttall.DeficitII
