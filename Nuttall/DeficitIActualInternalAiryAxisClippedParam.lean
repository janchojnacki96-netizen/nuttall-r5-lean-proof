import Nuttall.DeficitICauchyNativeInternalRealAxes
import Nuttall.DeficitIActualModelHorizontalAfterStopHeight

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar
noncomputable section

/-- The four literal internal model arcs can be written using the true
closed parameter clip up to their single first circle exit. This is
stronger than the singleton intersection and does not reselect a chart. -/
theorem actual_internalAiry_unitAxis_exact_parameter_clip
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (u : ℂ) (hu : ‖u‖=1)
    (hρ : 0<ρ) (hdhi : 0 < dhi) (hC : 2*dhi ≤ C₁) (hCut : C₁*ρ ≤ S) :
    ∃ t ∈ Ioo 0 (C₁*ρ),
      ‖D.Z (u*(t:ℂ))-A‖=ρ ∧
      d8InternalAiryUnitAxis D u C₁ ρ = (fun x : ℝ => D.Z (u*(x:ℂ))) '' Icc 0 t := by
  obtain ⟨t,ht,hSphere⟩ := d8InternalAiryUnitAxis_circle_singleton D u hu hρ hdhi hC hCut
  have he : ‖D.Z (u*(t:ℂ))-A‖=ρ := by
    have hMem : D.Z (u*(t:ℂ)) ∈ ({D.Z (u*(t:ℂ))} : Set ℂ) := mem_singleton _
    rw [← hSphere] at hMem
    exact hMem.2
  have hS : 0 ≤ S := ht.1.le.trans (ht.2.le.trans hCut)
  have ha : D.Z₁ 0≠0 := norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have hRay := cauchyLensRayData_of_chart hS ha hu D.zero
    (fun w hw => (D.first w hw).1) D.relativeFirst
  have hm := hRay.radius_strictMono
  have hti : t∈Icc 0 S := ⟨ht.1.le,ht.2.le.trans hCut⟩
  refine ⟨t,ht,he,?_⟩
  ext z
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,hBall⟩
    have hvS : v∈Icc 0 S := ⟨hv.1,hv.2.trans hCut⟩
    have hvR : ‖D.Z (u*(v:ℂ))-A‖≤ρ := by simpa only [mem_closedBall,dist_eq_norm] using hBall
    have hvT : v ≤ t := by
      by_contra! hh
      have hh' : ‖D.Z (u*(t:ℂ))-A‖ < ‖D.Z (u*(v:ℂ))-A‖ := hm hti hvS hh
      rw [he] at hh'
      exact (not_lt_of_ge hvR) hh'
    exact ⟨v,⟨hv.1,hvT⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    have hvS : v∈Icc 0 S := ⟨hv.1,hv.2.trans hti.2⟩
    have hh : ‖D.Z (u*(v:ℂ))-A‖ ≤ ‖D.Z (u*(t:ℂ))-A‖ := hm.monotoneOn hvS hti hv.2
    rw [he] at hh
    exact ⟨⟨v,⟨hv.1,hv.2.trans ht.2.le⟩,rfl⟩,mem_closedBall.mpr (by rwa [dist_eq_norm])⟩

/-- The two clipped real model axes have no stationary heights: in
the signed chart direction their height is strictly monotone (or
strictly antitone after reversing the real model coordinate). -/
theorem actual_internalAiry_real_axes_signed_height_order
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ τ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ)
    (hτ : 0≤τ) (hS : τ ≤ Q.S) :
    StrictMonoOn (fun t : ℝ => σ*(Z (t:ℂ)).im) (Icc 0 τ) ∧
    StrictAntiOn (fun t : ℝ => σ*(Z (-(t:ℂ))).im) (Icc 0 τ) := by
  have adm {t : ℝ} (ht : t∈Icc 0 τ) : (t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_of_nonneg ht.1]
    exact ht.2.trans hS
  have adm' {t : ℝ} (ht : t∈Icc 0 τ) : -(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1]
    exact ht.2.trans hS
  constructor
  · intro p hp v hv h
    exact C.model_horizontal_signed_height_lt (adm hp) (adm hv) (by simp) (by simpa using h)
  · intro p hp v hv h
    exact C.model_horizontal_signed_height_lt (adm' hv) (adm' hp) (by simp)
      (by simpa using neg_lt_neg h)

/-- Exact derivative of the signed physical height on each real
model axis. The positive and negative directions thus have no
stationary parameters anywhere on their admitted compact clips. -/
theorem actual_internalAiry_real_axis_signed_height_deriv
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ s t : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ)
    (hp : (s:ℂ)*(t:ℂ) ∈ closedBall (0:ℂ) Q.S) :
    HasDerivAt (fun x : ℝ => σ*(Z ((s:ℂ)*(x:ℂ))).im)
      (s*(σ*(Z₁ ((s:ℂ)*(t:ℂ))).im)) t := by
  have hL : HasDerivAt (fun x : ℝ => (s:ℂ)*(x:ℂ)) (s:ℂ) t := by
    have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa only [mul_one] using hc.const_mul (s:ℂ)
  have hZ : HasDerivAt (fun x : ℝ => Z ((s:ℂ)*(x:ℂ))) ((s:ℂ)*Z₁ ((s:ℂ)*(t:ℂ))) t := by
    have h := (C.inverse _ hp).1.scomp t hL
    simpa only [Function.comp_def,smul_eq_mul] using h
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ).const_mul σ
  have hi' : HasDerivAt (fun x : ℝ => σ*(Z ((s:ℂ)*(x:ℂ))).im)
      (σ*(((s:ℂ)*Z₁ ((s:ℂ)*(t:ℂ))).im)) t := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using hi
  have he : σ*(((s:ℂ)*Z₁ ((s:ℂ)*(t:ℂ))).im) = s*(σ*(Z₁ ((s:ℂ)*(t:ℂ))).im) := by
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
  rwa [he] at hi'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_unitAxis_exact_parameter_clip
#print axioms Nuttall.DeficitI.actual_internalAiry_real_axes_signed_height_order

#print axioms Nuttall.DeficitI.actual_internalAiry_real_axis_signed_height_deriv
