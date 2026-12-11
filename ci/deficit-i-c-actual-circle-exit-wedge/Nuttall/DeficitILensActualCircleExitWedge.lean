import Nuttall.DeficitILensActualCircleRadialInverse

/-! Exact old/new Airy wedge decision in an ordinary neighborhood of a
regular physical circle point. The angular comparator follows the
actual true ray at the same model radius; it is not frozen at the
angle of the circle/ray contact. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensCommonCollar
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Signed same-radius Airy exit wedge. For the lower tip this uses
the reflected angle (sign `−1`), independently of the S classifier. -/
def physicalSameRadiusExitWedge
    (F : ℂ→ℂ) (A u : ℂ) (σ x : ℝ) (w : ℂ) : Prop :=
  ∃ t∈Ioo 0 x, ‖F (A+t•u)‖=‖F w‖ ∧
    σ*(F (A+t•u)).arg<σ*(F w).arg ∧ σ*(F w).arg<0

private theorem slit_of_actual_axis
    {q : Scales} {A w : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ} {Cut : Set ℂ}
    (C : Chart q A F F₁ F₂ Z Z₁ σ)
    (hw : w∈closedBall A q.R) (hFw : F w∈closedBall (0:ℂ) q.S)
    (hAxis : ∀ t∈Icc 0 q.S, Z (-(t:ℂ))∈Cut) (hOff : w∉Cut) :
    F w∈Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! H
  let t := -(F w).re
  have ht₀ : 0≤t := neg_nonneg.mpr H.1
  have hT : F w= -(t:ℂ) := by
    apply Complex.ext
    · simp [t,Complex.neg_re]
    · simp [H.2]
  have ht : t∈Icc 0 q.S := by
    refine ⟨ht₀,?_⟩
    rwa [mem_closedBall,dist_zero_right,hT,norm_neg,Complex.norm_of_nonneg ht₀] at hFw
  exact hOff (by simpa only [←hT,C.left w hw hFw] using hAxis t ht)

private theorem eventually_sign_iff_of_ne
    {α : Type*} [TopologicalSpace α] {f : α→ℝ} {w : α}
    (hC : ContinuousAt f w) (h : f w≠0) :
    ∀ᶠ z in 𝓝 w, (0<f z ↔ 0<f w) := by
  by_cases H : 0<f w
  · have hNear : ∀ᶠ z in 𝓝 w, 0<f z := hC.tendsto.eventually (Ioi_mem_nhds H)
    filter_upwards [hNear] with z hz
    exact iff_of_true hz H
  · have H' : f w<0 := lt_of_le_of_ne (le_of_not_gt H) h
    have hNear : ∀ᶠ z in 𝓝 w, f z<0 := hC.tendsto.eventually (Iio_mem_nhds H')
    filter_upwards [hNear] with z hz
    exact iff_of_false hz.not_gt H

/-- At a regular circle point excluding the actual outward contact
and the old Airy ray, the actual true wedge is locally constant.
The ray-off-cut assumption is geometric only: for the upper and
lower physical verticals and the actual curved cut it follows from
their respective heights (strictly outside the cut's height range). -/
theorem actual_circle_true_exit_wedge_eventually_const
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ} {Cut : Set ℂ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0<dhi) (hρ : 0<ρ) (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S)
    (hSmall : q.K*(2*ρ)≤q.V⁻¹/8) (hu : ‖u‖=1) (hw : ‖w-A‖=ρ)
    (hAxis : ∀ t∈Icc 0 q.S, D.Z (-(t:ℂ))∈Cut)
    (hRayOff : ∀ t∈Ioo 0 (2*ρ), A+t•u∉Cut) (hOff : w∉Cut)
    (hOld : (F w).arg≠0) (hNew : w≠A+ρ•u) :
    ∀ᶠ z in 𝓝 w,
      (physicalSameRadiusExitWedge F A u σ (2*ρ) z ↔
        physicalSameRadiusExitWedge F A u σ (2*ρ) w) := by
  obtain ⟨τ,hτC,hτ⟩ := actual_circle_continuous_same_radius_anchor D C hdhi hρ hρR hρS
    hSmall hu hw
  obtain ⟨ht,hRadius⟩ := hτ.self_of_nhds
  let X (t : ℝ) := A+t•u
  have hX : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
  have hW (z : ℂ) (hz : ‖z-A‖≤2*ρ) :
      z∈closedBall A q.R ∧ F z∈closedBall (0:ℂ) q.S := by
    have hZ : z∈closedBall A q.R := by
      rw [mem_closedBall,dist_eq_norm]
      exact hz.trans hρR
    refine ⟨hZ,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact (C.forward_norm_le_dist_tip hZ).trans
      ((mul_le_mul_of_nonneg_left hz q.U_pos.le).trans hρS)
  have hDist (t : ℝ) (ht : 0≤t) : ‖X t-A‖=t := by
    simp only [X,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hu,mul_one]
  obtain ⟨hwR,hwS⟩ := hW w (by rw [hw]; linarith only [hρ])
  obtain ⟨hRefR,hRefS⟩ := hW (X (τ w)) (by rw [hDist _ ht.1.le]; exact ht.2.le)
  have hwSlit := slit_of_actual_axis C hwR hwS hAxis hOff
  have hRefSlit := slit_of_actual_axis C hRefR hRefS hAxis (hRayOff (τ w) ht)
  have hAngle : (F (X (τ w))).arg≠(F w).arg := by
    intro ha
    have hF : F (X (τ w))=F w := by
      nth_rw 1 [←Complex.norm_mul_exp_arg_mul_I (F (X (τ w)))]
      rw [show ‖F (X (τ w))‖=‖F w‖ from hRadius,ha,Complex.norm_mul_exp_arg_mul_I]
    have hP : X (τ w)=w := by
      rw [←C.left _ hRefR hRefS,hF,C.left w hwR hwS]
    have htEq : τ w=ρ := by
      rw [←hDist _ ht.1.le,hP,hw]
    apply hNew
    simpa only [X,htEq] using hP.symm
  have hσ : σ≠0 := by rcases C.sign with h|h <;> simp [h]
  let a (z : ℂ) := (F (X (τ z))).arg
  let b (z : ℂ) := (F z).arg
  have hb : ContinuousAt b w :=
    (Complex.continuousAt_arg hwSlit).comp (C.forward _ hwR).1.continuousAt
  have hXτ : Tendsto (fun z => X (τ z)) (𝓝 w) (𝓝 (X (τ w))) :=
    (hX.continuousAt.tendsto.comp hτC.tendsto)
  have hRfun : Tendsto (fun z => F (X (τ z))) (𝓝 w) (𝓝 (F (X (τ w)))) :=
    ((C.forward _ hRefR).1.continuousAt.tendsto.comp hXτ)
  have ha : ContinuousAt a w := (Complex.continuousAt_arg hRefSlit).tendsto.comp hRfun
  have hN₁ : σ*b w-σ*a w≠0 := by
    rw [←mul_sub]
    exact mul_ne_zero hσ (sub_ne_zero.mpr hAngle.symm)
  have hN₂ : -(σ*b w)≠0 := neg_ne_zero.mpr (mul_ne_zero hσ hOld)
  have hSG₁ := eventually_sign_iff_of_ne
    (show ContinuousAt (fun z => σ*b z-σ*a z) w from
      (continuousAt_const.mul hb).sub (continuousAt_const.mul ha)) hN₁
  have hSG₂ := eventually_sign_iff_of_ne
    (show ContinuousAt (fun z => -(σ*b z)) w from (continuousAt_const.mul hb).neg) hN₂
  have hMono := actual_forward_ray_radius_strictMono D C hdhi hu (by positivity) hρR hSmall
  have hLabel (z : ℂ) (hz : τ z∈Ioo 0 (2*ρ) ∧ ‖F (A+τ z•u)‖=‖F z‖) :
      physicalSameRadiusExitWedge F A u σ (2*ρ) z ↔
        (0<σ*b z-σ*a z ∧ 0< -(σ*b z)) := by
    constructor
    · rintro ⟨r,hr,hRad,hα,hβ⟩
      have he : r=τ z := hMono.injOn (Ioo_subset_Icc_self hr)
        (Ioo_subset_Icc_self hz.1) (hRad.trans hz.2.symm)
      rw [he] at hα
      exact ⟨sub_pos.mpr hα,neg_pos.mpr hβ⟩
    · rintro ⟨hα,hβ⟩
      exact ⟨τ z,hz.1,hz.2,sub_pos.mp hα,neg_pos.mp hβ⟩
  filter_upwards [hτ,hSG₁,hSG₂] with z hz hz₁ hz₂
  rw [hLabel z hz,hLabel w ⟨ht,hRadius⟩,hz₁,hz₂]

end

#print axioms Nuttall.DeficitI.actual_circle_true_exit_wedge_eventually_const

end Nuttall.DeficitI
