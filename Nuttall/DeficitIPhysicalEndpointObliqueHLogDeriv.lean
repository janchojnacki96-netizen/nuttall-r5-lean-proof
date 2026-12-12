import Nuttall.DeficitIPhysicalEndpointObliqueSeedLogDeriv

namespace Nuttall.DeficitI
open Complex Filter PhaseGraphSlope AnalyticEndpointChart EndpointMultiplier
open scoped Topology
noncomputable section

/-- At the only potentially horizontal upper oblique direction,
the actual square-root multiplier has strictly positive phase slope. -/
theorem physical_endpoint_oblique_endpointH_logDeriv_strict
    {a b u h R ε : ℝ} {B : ℂ} (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u)
    (hh : 0 ≤ h) (hR : 0 < R) (hε : 0 < ε) (hB : B^2 = (2:ℂ)*I*(b:ℂ)) :
    let A : ℂ := ⟨a,b⟩
    let G : ℂ → ℂ := fun ξ => phaseM u h R ε (A+ξ)
    let c : ℂ := 2*I*(b:ℂ)
    let H := endpointH c B G
    (G 0).re = -(G 0).im → 0 < (G 0).re →
      0 < (deriv H 0 / H 0).im := by
  intro A G c H hAng hPos
  have hbC : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hbC
  have hB' : B^2=c := hB
  have hBn : B ≠ 0 := by
    intro h
    rw [h] at hB'
    exact hc (by simpa only [zero_pow (by decide : (2:ℕ)≠0)] using hB'.symm)
  have hG : AnalyticAt ℂ G 0 :=
    phaseM_analytic_at_endpoint hu hh ha (by change 0 < |b|; rwa [abs_of_pos hb])
  have hGne : G 0 ≠ 0 := by
    intro h
    rw [h] at hPos
    exact (lt_irrefl 0) hPos
  let f := rootFactor c B
  have hf0 : f 0 = B := rootFactor_zero c B
  have hfA : AnalyticAt ℂ f 0 := by
    have he := endpointH_analytic (c:=c) (B₀:=B) (show AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 from analyticAt_const)
    have hFn : endpointH c B (fun _ : ℂ => (1:ℂ)) = f := by
      funext z
      simp [endpointH,f]
    rwa [hFn] at he
  have hfDiff := hfA.differentiableAt.hasDerivAt
  have hP0 : (fun ξ : ℂ => 1+ξ/c) 0 ≠ 0 := by simp
  have hE : ∀ᶠ ξ in 𝓝 (0:ℂ), (fun ξ : ℂ => f ξ^2) ξ = (fun ξ : ℂ => c+ξ) ξ := by
    have hN : ContinuousAt (fun ξ : ℂ => 1+ξ/c) 0 := by fun_prop
    filter_upwards [hN.eventually_ne hP0] with ξ hξ
    exact rootFactor_square hc hB hξ
  have hDer : HasDerivAt (fun ξ : ℂ => f ξ^2) 1 0 :=
    ((hasDerivAt_id' (0:ℂ)).const_add c).congr_of_eventuallyEq hE
  have hfEq : (2:ℂ)*B*deriv f 0 = 1 := by
    have hPow := (hfDiff.pow 2).unique hDer
    simpa [hf0] using hPow
  have hquot : deriv f 0 / B = (2*c)⁻¹ := by
    field_simp [hc,hBn]
    rw [← hB']
    linear_combination B * hfEq
  have hDerivative : deriv H 0 = deriv f 0 * (G 0) + B * deriv G 0 := by
    have hFn : f*G=H := by funext z; rfl
    simpa only [hFn,hf0] using (hfDiff.mul hG.differentiableAt.hasDerivAt).deriv
  have hH0 : H 0 = B * G 0 := by simp [H,endpointH,rootFactor_zero]
  have hSplit : deriv H 0 / H 0 = (2*c)⁻¹ + deriv G 0 / G 0 := by
    rw [← hquot,hDerivative,hH0]
    field_simp [hBn,hGne] <;> ring
  have hRoot : ((2*c)⁻¹).im = -(1/(4*b)) := by
    rw [Complex.inv_im,Complex.normSq_apply]
    simp only [c,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    field_simp [hb.ne']
    ring
  rw [hSplit,Complex.add_im,hRoot]
  have hGood : 1/(4*b) < (deriv G 0 / G 0).im :=
    physical_endpoint_multiplier_oblique_logDeriv_strict ha hb hu hh hR hε hAng hPos
  linarith only [hGood]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_endpoint_oblique_endpointH_logDeriv_strict
