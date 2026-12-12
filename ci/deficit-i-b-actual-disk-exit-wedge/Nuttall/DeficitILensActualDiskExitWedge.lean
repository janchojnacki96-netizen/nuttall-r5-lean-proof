import Nuttall.DeficitILensActualCircleExitWedge

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensCommonCollar
open scoped Topology
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 600000 in
/-- Extend the checked same-radius wedge to a strict disk interior
without changing the actual doubled outer cutoff. Apply local radius
coverage at the smaller physical radius, then use uniqueness on the
original whole actual vertical to rule out any second anchor. -/
theorem actual_disk_true_exit_wedge_eventually_const
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ} {Cut : Set ℂ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0 < dhi) (hρ : 0 < ρ) (hρR : 2*ρ ≤ q.R) (hρS : q.U*(2*ρ) ≤ q.S)
    (hSmall : q.K*(2*ρ) ≤ q.V⁻¹/8) (hu : ‖u‖=1)
    (hr₀ : 0 < ‖w-A‖) (hrρ : ‖w-A‖ ≤ ρ)
    (hAxis : ∀ t∈Icc 0 q.S, D.Z (-(t:ℂ))∈Cut)
    (hRayOff : ∀ t∈Ioo 0 (2*ρ), A+t•u∉Cut) (hOff : w∉Cut)
    (hOld : (F w).arg≠0) (hNew : w≠A+‖w-A‖•u) :
    ∀ᶠ z in 𝓝 w,
      (physicalSameRadiusExitWedge F A u σ (2*ρ) z ↔
        physicalSameRadiusExitWedge F A u σ (2*ρ) w) := by
  let r := ‖w-A‖
  have hr : 0 < r := hr₀
  have hr₂ : 2*r ≤ 2*ρ := mul_le_mul_of_nonneg_left hrρ (by norm_num)
  have hrR := hr₂.trans hρR
  have hrS := (mul_le_mul_of_nonneg_left hr₂ q.U_pos.le).trans hρS
  have hA : A∈closedBall A q.R := mem_closedBall_self
    ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ.le).trans hρR)
  have hK : 0 ≤ q.K := (norm_nonneg _).trans (C.forward A hA).2.2.2
  have hrK := (mul_le_mul_of_nonneg_left hr₂ hK).trans hSmall
  have hCutR (s : ℝ) (hs : s∈Ioo 0 (2*r)) : A+s•u∉Cut :=
    hRayOff s ⟨hs.1,hs.2.trans_le hr₂⟩
  obtain ⟨T,_,hT⟩ :=
    actual_circle_continuous_same_radius_anchor D C hdhi hr hrR hrS hrK hu (show ‖w-A‖=r from rfl)
  have hSmallW := actual_circle_true_exit_wedge_eventually_const D C hdhi hr hrR hrS hrK hu
    (show ‖w-A‖=r from rfl) hAxis hCutR hOff hOld hNew
  have hMono := actual_forward_ray_radius_strictMono D C hdhi hu
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hρ.le) hρR hSmall
  have hSame (z : ℂ) (hZ : T z∈Ioo 0 (2*r) ∧ ‖F (A+T z•u)‖=‖F z‖) :
      physicalSameRadiusExitWedge F A u σ (2*ρ) z ↔
        physicalSameRadiusExitWedge F A u σ (2*r) z := by
    constructor
    · rintro ⟨s,hs,hEq,hL,hU⟩
      have hT' : T z∈Ioo 0 (2*ρ) := ⟨hZ.1.1,hZ.1.2.trans_le hr₂⟩
      have hEq' := hMono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hT')
        (hEq.trans hZ.2.symm)
      subst s
      exact ⟨T z,hZ.1,hEq,hL,hU⟩
    · rintro ⟨s,hs,hEq,hL,hU⟩
      exact ⟨s,⟨hs.1,hs.2.trans_le hr₂⟩,hEq,hL,hU⟩
  have hTw := Filter.Eventually.self_of_nhds hT
  filter_upwards [hT,hSmallW] with z hz hW
  exact (hSame z hz).trans (hW.trans (hSame w hTw).symm)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_disk_true_exit_wedge_eventually_const
