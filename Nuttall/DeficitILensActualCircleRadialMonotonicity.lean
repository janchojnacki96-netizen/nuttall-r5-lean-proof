import Nuttall.DeficitILensActualCircleRadialCoverage

/-! Strict radial monotonicity of the true physical outward ray in
the same chart, from its forward second derivative. This gives the
unique radial parameter, not the sector or the Airy field itself. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

set_option autoImplicit false

/-- The actual chart's forward derivative at the center is at
least the reciprocal of the certified inverse Lipschitz cap. -/
theorem LensCommonCollar.Chart.center_forward_norm_lower
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (C : Chart q A F F₁ F₂ Z Z₁ σ) (hZ : Z₁ 0≠0) :
    q.V⁻¹≤‖F₁ A‖ := by
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hInv := (C.inverse 0 (mem_closedBall_self hS.le)).2
  rw [C.zero] at hInv
  have hF : F₁ A≠0 := by
    intro H
    rw [H,inv_zero] at hInv
    exact hZ hInv
  have hs := C.inverse_speed (mem_ball_self hS : (0:ℂ)∈ball (0:ℂ) q.S)
  rw [hInv,norm_inv] at hs
  have hMul := mul_le_mul_of_nonneg_right hs (norm_nonneg (F₁ A))
  rw [inv_mul_cancel₀ (norm_pos_iff.mpr hF).ne'] at hMul
  rw [inv_eq_one_div]
  exact (div_le_iff₀ q.V_pos).2 (by simpa only [mul_comm] using hMul)

/-- The smallness condition is the explicit rank guard on the same
fixed chart data. No bound for a different complex direction or
a second independently chosen chart is used. -/
theorem actual_forward_ray_radius_strictMono
    {q : Scales} {A u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi x : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0<dhi) (hu : ‖u‖=1) (hx : 0≤x) (hxR : x≤q.R)
    (hSmall : q.K*x≤q.V⁻¹/8) :
    StrictMonoOn (fun t : ℝ => ‖F (A+t•u)‖) (Icc 0 x) := by
  have hS : 0<q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have hZ : D.Z₁ 0≠0 := norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have hF₁ := C.center_forward_norm_lower hZ
  have hF : F₁ A≠0 := norm_pos_iff.mp ((inv_pos.mpr q.V_pos).trans_le hF₁)
  have hF₀ := C.right 0 (mem_closedBall_self hS.le)
  rw [C.zero] at hF₀
  let f (z : ℂ) := F (A+z)
  let f₁ (z : ℂ) := F₁ (A+z)
  have hW (z : ℂ) (hz : z∈closedBall (0:ℂ) x) : A+z∈closedBall A q.R := by
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact hz.trans hxR
  have haf : F₁ A=f₁ 0 := by simp [f₁]
  have hDer (z : ℂ) (hz : z∈closedBall (0:ℂ) x) : HasDerivAt f (f₁ z) z := by
    have H := ((C.forward _ (hW z hz)).1).comp z ((hasDerivAt_id' z).const_add A)
    simpa only [f,f₁,Function.comp_def,mul_one] using H
  have hD (z : ℂ) (hz : z∈closedBall (0:ℂ) x) :
      HasDerivAt f₁ (F₂ (A+z)) z := by
    have H := ((C.forward _ (hW z hz)).2.2.1).comp z ((hasDerivAt_id' z).const_add A)
    simpa only [f₁,Function.comp_def,mul_one] using H
  have hRel (z : ℂ) (hz : z∈closedBall (0:ℂ) x) : ‖f₁ z-f₁ 0‖≤‖f₁ 0‖/8 := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hD z hz).hasDerivWithinAt)
      (fun z hz => (C.forward _ (hW z hz)).2.2.2)
      (convex_closedBall (0:ℂ) x) (mem_closedBall_self hx) hz
    rw [sub_zero] at H
    have hr : ‖z‖≤x := by simpa only [mem_closedBall,dist_zero_right] using hz
    have hk : 0≤q.K := (norm_nonneg _).trans (C.forward _ (hW 0 (mem_closedBall_self hx))).2.2.2
    exact H.trans ((mul_le_mul_of_nonneg_left hr hk).trans
      (hSmall.trans (div_le_div_of_nonneg_right (show q.V⁻¹≤‖f₁ 0‖ from by rwa [←haf]) (by norm_num))))
  have hf₀ : f 0=0 := by simpa [f] using hF₀
  have D' := cauchyLensRayData_of_chart hx (show f₁ 0≠0 from by rwa [←haf]) hu hf₀ hDer hRel
  simpa only [f,Complex.real_smul,mul_comm u,sub_zero] using D'.radius_strictMono

/-- Existence and uniqueness at every point of the actual circle.
This is the literal varying radius matching in the manuscript, not
an approximation replacing the wedge with one constant angle. -/
theorem actual_circle_unique_same_radius_anchor
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0<dhi) (hρ : 0<ρ) (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S)
    (hSmall : q.K*(2*ρ)≤q.V⁻¹/8) (hu : ‖u‖=1) (hw : ‖w-A‖=ρ) :
    ∃! t : ℝ, t∈Ioo 0 (2*ρ) ∧ ‖F (A+t•u)‖=‖F w‖ := by
  have hMono := actual_forward_ray_radius_strictMono D C hdhi hu (by positivity) hρR hSmall
  obtain ⟨t,ht,hEq⟩ := actual_circle_model_radius_has_ray_anchor D C hdhi hρ hρR hρS hu hw
  exact ⟨t,⟨ht,hEq⟩,fun r hr =>
    hMono.injOn (Ioo_subset_Icc_self hr.1) (Ioo_subset_Icc_self ht) (hr.2.trans hEq.symm)⟩

end

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.center_forward_norm_lower
#print axioms Nuttall.DeficitI.actual_forward_ray_radius_strictMono
#print axioms Nuttall.DeficitI.actual_circle_unique_same_radius_anchor

end Nuttall.DeficitI
