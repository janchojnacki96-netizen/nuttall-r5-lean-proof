import Nuttall.DeficitICauchyActualStoppedHOldAiryExit

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar
open scoped Topology
noncomputable section

/-- Away from the actual outward ray, in the strict negative argument
part of the upper disk, the exit shift is locally constant. The
potential zero of the angular comparison is a point on the *true*
physical ray by same-radius polar injectivity. Thus this comparison
does not add a second artificial arc to the face schedule. -/
theorem actual_upper_sameRadiusExitWedge_eventually_constant_neg_arg
    {ρ dlo dhi : ℝ} {A w : ℂ} {L F F₁ F₂ : ℂ → ℂ}
    (Q : Scales)
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ 1)
    (hdhi : 0 < dhi) (hInner : 0 < ‖w-A‖) (hDisk : ‖w-A‖ < ρ)
    (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S) (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hArg : (F w).arg < 0) (hModel : F w ∈ closedBall (0 : ℂ) Q.S)
    (hOff : ∀ t ∈ Ioo 0 (2*ρ), w ≠ A+t•I)
    (hTrueNeg : ∀ t ∈ Ioo 0 (2*ρ), (F (A+t•I)).arg < 0) :
    ∀ᶠ z in 𝓝 w,
      physicalSameRadiusExitWedge F A I 1 (2*ρ) z ↔ physicalSameRadiusExitWedge F A I 1 (2*ρ) w := by
  let r := ‖w-A‖
  let X : ℝ → ℂ := fun t => A+t•I
  have hρ : 0 < ρ := hInner.trans hDisk
  have hrρ : 2*r ≤ 2*ρ := by change 2*‖w-A‖ ≤ 2*ρ; linarith only [hDisk]
  obtain ⟨τ,hτC,hτ⟩ := actual_circle_continuous_same_radius_anchor D C hdhi hInner
    (hrρ.trans hρR) ((mul_le_mul_of_nonneg_left hrρ Q.U_pos.le).trans hρS)
    ((mul_le_mul_of_nonneg_left hrρ Q.K_nonneg).trans hSmall)
    Complex.norm_I (show ‖w-A‖ = r from rfl)
  have hτA := hτ.self_of_nhds
  have hτI : τ w ∈ Ioo 0 (2*ρ) := ⟨hτA.1.1,hτA.1.2.trans_le hrρ⟩
  have hPhys (t : ℝ) (ht : t ∈ Ioo 0 (2*ρ)) : X t ∈ closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,show X t-A = t•I by simp [X],
      norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,Complex.norm_I,mul_one]
    exact ht.2.le.trans hρR
  have hw : w ∈ closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    linarith only [hDisk,hρR,hρ]
  have hRad : StrictMonoOn (fun t : ℝ => ‖F (X t)‖) (Icc 0 (2*ρ)) :=
    actual_forward_ray_radius_strictMono D C hdhi Complex.norm_I (by linarith only [hρ]) hρR hSmall
  have hZDiff : (F (X (τ w))).arg ≠ (F w).arg := by
    intro he
    have hp : F (X (τ w)) = F w := by
      calc
        F (X (τ w)) = (‖F (X (τ w))‖:ℂ) * exp (((F (X (τ w))).arg : ℂ)*I) :=
          (Complex.norm_mul_exp_arg_mul_I _).symm
        _ = (‖F w‖:ℂ) * exp (((F w).arg : ℂ)*I) := by rw [hτA.2,he]
        _ = F w := Complex.norm_mul_exp_arg_mul_I _
    have hXmodel : F (X (τ w)) ∈ closedBall (0 : ℂ) Q.S := by rwa [hp]
    apply hOff (τ w) hτI
    change w = X (τ w)
    calc
      w = D.Z (F w) := (C.left w hw hModel).symm
      _ = D.Z (F (X (τ w))) := congrArg D.Z hp.symm
      _ = X (τ w) := C.left _ (hPhys _ hτI) hXmodel
  have slitNeg {v : ℂ} (hv : v.arg < 0) : v ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (Complex.arg_neg_iff.mp hv).ne)
  have hRefSlit : F (X (τ w)) ∈ Complex.slitPlane := slitNeg (hTrueNeg _ hτI)
  have hFc := (C.forward w hw).1.continuousAt
  have hθ : ContinuousAt (fun z => (F z).arg) w :=
    (Complex.continuousAt_arg (slitNeg hArg)).comp hFc
  have hXc : Continuous X := continuous_const.add (continuous_id.smul continuous_const)
  have hfτ : Tendsto (fun z => F (X (τ z))) (𝓝 w) (𝓝 (F (X (τ w)))) :=
    ((C.forward _ (hPhys _ hτI)).1.continuousAt.tendsto).comp
      (hXc.continuousAt.tendsto.comp hτC.tendsto)
  have hθτ : ContinuousAt (fun z => (F (X (τ z))).arg) w :=
    (Complex.continuousAt_arg hRefSlit).tendsto.comp hfτ
  have hN : ∀ᶠ z in 𝓝 w, (F z).arg < 0 := hθ.tendsto.eventually (Iio_mem_nhds hArg)
  have hCmp : ∀ᶠ z in 𝓝 w, (F (X (τ z))).arg < (F z).arg ↔
      (F (X (τ w))).arg < (F w).arg := by
    rcases lt_or_gt_of_ne hZDiff with hp|hp
    · exact ((hθτ.sub hθ).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hp))).mono
        fun _ hz => iff_of_true (sub_neg.mp hz) hp
    · exact ((hθ.sub hθτ).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hp))).mono
        fun _ hz => iff_of_false (not_lt_of_gt (sub_neg.mp hz)) (not_lt_of_gt hp)
  have hW (z : ℂ) (t : ℝ) (ht : t ∈ Ioo 0 (2*ρ))
      (hEq : ‖F (X t)‖ = ‖F z‖) (hn : (F z).arg < 0) :
      physicalSameRadiusExitWedge F A I 1 (2*ρ) z ↔ (F (X t)).arg < (F z).arg := by
    constructor
    · rintro ⟨v,hv,hEq',hvθ,_⟩
      have he : v = t := hRad.injOn ⟨hv.1.le,hv.2.le⟩ ⟨ht.1.le,ht.2.le⟩ (hEq'.trans hEq.symm)
      subst v
      simpa only [one_mul] using hvθ
    · intro hh
      exact ⟨t,ht,hEq,by simpa only [one_mul] using hh,by simpa only [one_mul] using hn⟩
  filter_upwards [hτ,hN,hCmp] with z htz hz hc
  exact (hW z (τ z) ⟨htz.1.1,htz.1.2.trans_le hrρ⟩ htz.2 hz).trans
    (hc.trans (hW w (τ w) hτI hτA.2 hArg).symm)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_sameRadiusExitWedge_eventually_constant_neg_arg
