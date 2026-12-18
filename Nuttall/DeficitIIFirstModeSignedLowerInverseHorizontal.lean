import Nuttall.DeficitIIFirstModeSignedUpperInverseHorizontal
import Nuttall.DeficitID10ActualNativeGeometryContour
import Mathlib.Analysis.Complex.RealDeriv

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI LensCommonCollar RightStripBoundary LensEndpointActualLift
open EndpointPositivity
open scoped Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Compare complex derivatives of two reflected holomorphic germs
by differentiating them on the real axis, where conjugation fixes the
parameter. Thus the comparison needs only the local germ. -/
theorem firstMode_center_derivatives_of_conjugate_germs
    {L U : ℂ → ℂ} {l u : ℂ}
    (hL : HasDerivAt L l 0) (hU : HasDerivAt U u 0)
    (hRef : ∀ᶠ z in 𝓝 (0:ℂ), L (conj z) = conj (U z)) :
    l = conj u := by
  let f : ℝ → ℂ := fun t => (t:ℂ)
  have hc : HasDerivAt f (1:ℂ) (0:ℝ) :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hf : Tendsto f (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    simpa [f] using hc.continuousAt.tendsto
  have hL' : HasDerivAt (fun t : ℝ => L (f t)) l 0 := by
    have hh : HasDerivAt L l (f 0) := by simpa [f] using hL
    simpa only [one_smul,Function.comp_def] using hh.scomp (0:ℝ) hc
  have hU' : HasDerivAt (fun t : ℝ => U (f t)) u 0 := by
    have hh : HasDerivAt U u (f 0) := by simpa [f] using hU
    simpa only [one_smul,Function.comp_def] using hh.scomp (0:ℝ) hc
  have hU'' : HasDerivAt (fun t : ℝ => conj (U (f t))) (conj u) 0 :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hU'
  have hg : (fun t : ℝ => L (f t)) =ᶠ[𝓝 0] (fun t : ℝ => conj (U (f t))) := by
    filter_upwards [hf.eventually hRef] with t ht
    simpa only [f,Complex.conj_ofReal] using ht
  exact hL'.deriv.symm.trans (hU''.congr_of_eventuallyEq hg).deriv

/-- The signed lower inverse has the same quantitative inward
horizontal component as the upper inverse, by actual chart reflection. -/
theorem firstMode_signed_lower_inverse_center_horizontal
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ} (S : TempoA16Saddle e lam)
    (he : 0 ≤ e) (hSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl) :
    ‖L.Z₁ 0‖/2 ≤ (-L.Z₁ 0).re := by
  have hA : endpointPoint S.a S.b (-1) = conj (endpointPoint S.a S.b 1) := by
    apply Complex.ext <;> simp [endpointPoint]
  have hCast {A B : ℂ} (h : A = B) {F : ℂ → ℂ}
      (D : PhysicalEndpointInverseCertificate A F rl sl dloL dhiL KL) :
      ((h ▸ D : PhysicalEndpointInverseCertificate B F rl sl dloL dhiL KL)).Z = D.Z := by
    cases h
    rfl
  let L' : PhysicalEndpointInverseCertificate (conj (endpointPoint S.a S.b 1))
      (d66Chart S (-1)) rl sl dloL dhiL KL := hA ▸ L
  have he1 : e≤1 := by linarith only [hSmall]
  have hNear := physicalEndpointInverse_height_reflection_eventually
    U L' hsu hsl hrl (d66_signed_forward_reflection S he he1 hbudget)
  have hZEq : L'.Z = L.Z := hCast hA L
  rw [hZEq] at hNear
  have hL := (L.first 0 (Metric.mem_closedBall_self hsl.le)).1
  have hU := (U.first 0 (Metric.mem_closedBall_self hsu.le)).1
  have hDer := firstMode_center_derivatives_of_conjugate_germs hL hU hNear
  rw [hDer,Complex.norm_conj,Complex.neg_re,Complex.conj_re,← Complex.neg_re]
  exact firstMode_signed_upper_inverse_center_horizontal S he hSmall hbudget U

end
end Nuttall.DeficitII
