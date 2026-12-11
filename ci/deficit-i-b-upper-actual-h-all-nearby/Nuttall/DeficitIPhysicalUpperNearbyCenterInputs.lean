import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Nuttall.DeficitITruncatedDeformation
import Mathlib.Analysis.Analytic.ChangeOrigin

/-! All geometry needed by the regular upper seam theorem persists
for nearby heights of the very same physical vertical. The positive
radial derivative is supplied by the actual radial chart theorem,
not postulated as a limit for H. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set TruncatedDeformation
open scoped Topology
noncomputable section

theorem physical_upper_regular_nearby_center_inputs
    {a b t r s dlo dhi K : ℝ} {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ}
    (Z : PhysicalEndpointInverseCertificate (cartPoint a b) L r s dlo dhi K)
    {g : ℝ → ℂ} (ht : 0 < t)
    (hl : g t ∈ ball (0:ℂ) s) (hRe : 0 < (g t).re) (hIm : (g t).im < 0)
    (hTube : Z.Z (g t) ∈ U)
    (hL : AnalyticAt ℂ L (cartPoint a (b+t)-cartPoint a b))
    (hGrow : 0 < (Z.Z₁ (g t)*g t).im)
    (hCurve : ∀ᶠ t' in 𝓝 t, ContinuousAt g t' ∧ Z.Z (g t')=cartPoint a (b+t') ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t') :
    ∀ᶠ t' in 𝓝 t,
      0 < t' ∧ g t' ∈ ball (0:ℂ) s ∧ 0 < (g t').re ∧ (g t').im < 0 ∧
      Z.Z (g t')=cartPoint a (b+t') ∧ Z.Z (g t') ∈ U ∧
      AnalyticAt ℂ L (cartPoint a (b+t')-cartPoint a b) ∧
      0 < (Z.Z₁ (g t')*g t').im ∧
      (∀ᶠ v in 𝓝 t', ContinuousAt g v ∧ (Z.Z (g v)).re=a ∧
        ∃ c > 0, HasDerivAt (fun x => Complex.normSq (g x)) c v) := by
  let W₀ := fun t' : ℝ => cartPoint a (b+t')
  let A := cartPoint a b
  have hcT := Filter.Eventually.self_of_nhds hCurve
  have hc : ContinuousAt g t ∧ Z.Z (g t)=W₀ t ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t := by
    obtain ⟨hc₁,hc₂,hc₃⟩ := hcT
    exact ⟨hc₁,by change Z.Z (g t)=cartPoint a (b+t); exact hc₂,hc₃⟩
  have hg : Tendsto g (𝓝 t) (𝓝 (g t)) := hc.1
  have hW : Continuous W₀ := by unfold W₀ cartPoint; fun_prop
  have hWT : Tendsto W₀ (𝓝 t) (𝓝 (W₀ t)) := hW.continuousAt
  have hWU : W₀ t ∈ U := hc.2.1 ▸ hTube
  have hPos : ∀ᶠ t' in 𝓝 t, 0<t' := Ioi_mem_nhds ht
  have hB : ∀ᶠ t' in 𝓝 t, g t' ∈ ball (0:ℂ) s :=
    hg.eventually (isOpen_ball.mem_nhds hl)
  have hRT : Tendsto Complex.re (𝓝 (g t)) (𝓝 (g t).re) := Complex.continuous_re.continuousAt
  have hIT : Tendsto Complex.im (𝓝 (g t)) (𝓝 (g t).im) := Complex.continuous_im.continuousAt
  have hR := (hRT.comp hg).eventually (Ioi_mem_nhds hRe)
  have hI := (hIT.comp hg).eventually (Iio_mem_nhds hIm)
  have hTN := hWT.eventually (hU.mem_nhds hWU)
  have hShift : Tendsto (fun t' => W₀ t'-A) (𝓝 t) (𝓝 (W₀ t-A)) :=
    (hW.continuousAt.sub continuousAt_const)
  have hLN := hShift.eventually hL.eventually_analyticAt
  have hZ₁ : ContinuousAt Z.Z₁ (g t) :=
    (Z.second (g t) (ball_subset_closedBall hl)).1.continuousAt
  have hGrowC : ContinuousAt (fun z => (Z.Z₁ z*z).im) (g t) :=
    Complex.continuous_im.continuousAt.comp (hZ₁.mul continuousAt_id)
  have hGT : Tendsto (fun z => (Z.Z₁ z*z).im) (𝓝 (g t)) (𝓝 ((Z.Z₁ (g t)*g t).im)) :=
    hGrowC
  have hGN := (hGT.comp hg).eventually (Ioi_mem_nhds hGrow)
  have hNested := hCurve.eventually_nhds
  filter_upwards [hPos,hB,hR,hI,hCurve,hTN,hLN,hGN,hNested]
    with t' ht' hb' hr' hi' hg' hU' hL' hGrow' hAround
  refine ⟨ht',hb',hr',hi',hg'.2.1,?_,hL',hGrow',?_⟩
  · rw [hg'.2.1]
    exact hU'
  · filter_upwards [hAround] with v hv
    exact ⟨hv.1,by rw [hv.2.1,cartPoint_re],hv.2.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_regular_nearby_center_inputs
