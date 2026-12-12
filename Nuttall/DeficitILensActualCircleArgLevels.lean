import Nuttall.DeficitILensActualCircleChartGuards

/-! The old Airy model ray and the correction-wedge edges can each
remove at most one point from one actual physical circle. This is
a local chart statement, not a global contour or a seam jump. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

set_option autoImplicit false

/-- Fixed model direction meets the physical circle at most once.
The actual chart bound identifies both points with the same inverse;
radial monotonicity is the existing exact Cauchy lens result. -/
theorem actual_circle_chart_arg_subsingleton
    {q : Scales} {A : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hρ : 0≤ρ) (hρR : ρ≤q.R) (hρS : q.U*ρ≤q.S) (hdhi : 0<dhi) (θ : ℝ) :
    {w : ℂ | ‖w-A‖=ρ ∧ (F w).arg=θ}.Subsingleton := by
  let u := Complex.exp ((θ:ℂ)*Complex.I)
  have hu : ‖u‖=1 := by
    simp [u,Complex.norm_exp,Complex.mul_re]
  have ha : D.Z₁ 0≠0 :=
    norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have hS : 0≤q.S := (mul_nonneg q.U_pos.le hρ).trans hρS
  have D' := cauchyLensRayData_of_chart hS ha hu D.zero
    (fun w hw => (D.first w hw).1) D.relativeFirst
  have hCoord (w : ℂ) (hw : ‖w-A‖=ρ ∧ (F w).arg=θ) :
      ‖F w‖∈Icc 0 q.S ∧ D.Z (u*(‖F w‖:ℂ))=w := by
    have hW : w∈closedBall A q.R := by
      rw [mem_closedBall,dist_eq_norm,hw.1]
      exact hρR
    have hFw := C.forward_norm_le_dist_tip hW
    rw [hw.1] at hFw
    have hn := hFw.trans hρS
    have hModel : F w∈closedBall (0:ℂ) q.S := by
      rwa [mem_closedBall,dist_zero_right]
    have hpolar : u*(‖F w‖:ℂ)=F w := by
      rw [mul_comm]
      unfold u
      rw [←hw.2]
      exact Complex.norm_mul_exp_arg_mul_I _
    exact ⟨⟨norm_nonneg _,hn⟩,by rw [hpolar]; exact C.left w hW hModel⟩
  intro w₁ hw₁ w₂ hw₂
  have h₁ := hCoord w₁ hw₁
  have h₂ := hCoord w₂ hw₂
  have hNormEq : ‖D.Z (u*(‖F w₁‖:ℂ))-A‖=‖D.Z (u*(‖F w₂‖:ℂ))-A‖ := by
    rw [h₁.2,h₂.2,hw₁.1,hw₂.1]
  have hRadEq : ‖F w₁‖=‖F w₂‖ := D'.radius_strictMono.injOn h₁.1 h₂.1 hNormEq
  calc
    w₁ = D.Z (u*(‖F w₁‖:ℂ)) := h₁.2.symm
    _ = D.Z (u*(‖F w₂‖:ℂ)) := by rw [hRadEq]
    _ = w₂ := h₂.2

/-- An already chosen finite list of Airy branch thresholds adds
only a finite set of physical points. In particular, one may omit
the cancelled old ray for the a.e. circle tracing argument, without
asserting pointwise cancellation there. -/
theorem actual_circle_chart_finite_arg_levels
    {q : Scales} {A : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hρ : 0≤ρ) (hρR : ρ≤q.R) (hρS : q.U*ρ≤q.S) (hdhi : 0<dhi)
    {T : Set ℝ} (hT : T.Finite) :
    {w : ℂ | ‖w-A‖=ρ ∧ (F w).arg∈T}.Finite := by
  have H : (⋃ θ∈T, {w : ℂ | ‖w-A‖=ρ ∧ (F w).arg=θ}).Finite :=
    hT.biUnion (fun θ _ => (actual_circle_chart_arg_subsingleton D C hρ hρR hρS hdhi θ).finite)
  apply H.subset
  intro w hw
  apply Set.mem_iUnion.2
  refine ⟨(F w).arg,Set.mem_iUnion.2 ⟨hw.2,?_⟩⟩
  exact ⟨hw.1,rfl⟩

end

#print axioms Nuttall.DeficitI.actual_circle_chart_arg_subsingleton
#print axioms Nuttall.DeficitI.actual_circle_chart_finite_arg_levels

end Nuttall.DeficitI
