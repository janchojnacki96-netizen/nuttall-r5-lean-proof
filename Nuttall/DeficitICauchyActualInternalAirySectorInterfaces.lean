import Nuttall.DeficitICauchyNativeInternalRealAxes

/-! Exact compact, literal geometric exceptional rays of the Airy-sector
switches at one physical endpoint. Negative-model-axis points are not
silently equated with K. Whole-K exclusion is a separate geometric result. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open LensEndpointAngles LensEndpointActualExit

noncomputable section
set_option autoImplicit false

def d8InternalAirySectorInterfaces
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) (C₁ ρ : ℝ) : Set ℂ :=
  d8InternalAiryRealAxes D C₁ ρ ∪
    (d8InternalAiryOblique D false C₁ ρ ∪ d8InternalAiryOblique D true C₁ ρ)

theorem d8InternalAirySectorInterfaces_isCompact
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) (hCut : C₁*ρ≤S) :
    IsCompact (d8InternalAirySectorInterfaces D C₁ ρ) :=
  (d8InternalAiryRealAxes_isCompact D hCut).union
    ((d8InternalAiryOblique_isCompact D false hCut).union (d8InternalAiryOblique_isCompact D true hCut))

theorem d8InternalAirySectorInterfaces_subset_closedBall
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) :
    d8InternalAirySectorInterfaces D C₁ ρ ⊆ closedBall A ρ := by
  rintro z ((h|h)|(h|h)) <;> exact h.2

/-- Admission at the literal angular threshold ±2π/3 on the same actual
forward/inverse chart. The physical disk guard bounds the radial index
strictly below the artificial chart cutoff scale, with no extrapolation. -/
theorem d8ActualObliqueModelAxis_admission
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤C₁)
    (hR : ρ≤r) (hS : 0≤S) (bank : Bool) {z : ℂ} (hz : z∈closedBall A ρ)
    (hm : L (z-A)∈closedBall (0:ℂ) S)
    (harg : (L (z-A)).arg=(if bank then 2*Real.pi/3 else -(2*Real.pi/3))) :
    z∈d8InternalAiryOblique D bank C₁ ρ := by
  let l := L (z-A)
  have hZ : D.Z l = z := D.left z (mem_closedBall.mpr ((mem_closedBall.mp hz).trans hR)) hm
  have hDist := (D.distortion 0 (mem_closedBall_self hS) l hm).1
  rw [sub_zero,D.zero,hZ] at hDist
  have hDen : 0<(10/9:ℝ)*dhi := by positivity
  have hz' : ‖z-A‖≤ρ := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
  have hRad := (div_le_iff₀ hDen).mp (hDist.trans hz')
  have hComp : (10/9:ℝ)*dhi<C₁ := by linarith only [hdhi,hC]
  have hl : ‖l‖<C₁*ρ :=
    hRad.trans_lt ((mul_lt_mul_of_pos_left hComp hρ).trans_eq (mul_comm ρ C₁))
  have hDir : lensRay bank ‖l‖=l := by
    have hA : lensAngle bank (Real.pi/3)=l.arg := (lensRay_angle bank).trans harg.symm
    rw [lensRay,lensRayDir,hA]
    exact Complex.norm_mul_exp_arg_mul_I l
  exact ⟨⟨‖l‖,⟨norm_nonneg l,hl.le⟩,by change D.Z (lensRay bank ‖l‖)=z; rw [hDir,hZ]⟩,hz⟩

/-- Thus a point in the same genuinely admitted disk and outside these
compact physical interfaces is in a strict Airy argument sector. -/
theorem d8ActualModel_sector_guards_of_offInternalInterfaces
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤C₁)
    (hR : ρ≤r) (hS : 0≤S) {z : ℂ} (hz : z∈closedBall A ρ)
    (hm : L (z-A)∈closedBall (0:ℂ) S)
    (hOff : z∉d8InternalAirySectorInterfaces D C₁ ρ) :
    let l := L (z-A)
    l∈Complex.slitPlane ∧ l.arg≠0 ∧ l.arg≠2*Real.pi/3 ∧ l.arg≠ -(2*Real.pi/3) := by
  intro l
  have hI : l.im≠0 := by
    intro hi
    exact hOff (Or.inl (d8ActualRealModelAxes_admission D hρ hdhi hC hR hS hz hm hi))
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inr hI),
    fun e => hI (Complex.arg_eq_zero_iff.mp e).2, ?_, ?_⟩
  · intro hp
    have a : (L (z-A)).arg=(if true then 2*Real.pi/3 else -(2*Real.pi/3)) := by simp only [if_true]; exact hp
    exact hOff (Or.inr (Or.inr (d8ActualObliqueModelAxis_admission D hρ hdhi hC hR hS true hz hm a)))
  · intro hp
    have a : (L (z-A)).arg=(if false then 2*Real.pi/3 else -(2*Real.pi/3)) := by
      simp only [Bool.false_eq_true,if_false]; exact hp
    exact hOff (Or.inr (Or.inl (d8ActualObliqueModelAxis_admission D hρ hdhi hC hR hS false hz hm a)))

theorem CauchyLensEndpointAssemblyData.nativeFrame_internalSectorInterfaces_finite_contacts
    (E : CauchyLensEndpointAssemblyData) (p : CauchyLensEndpointPiece)
    {L : ℂ→ℂ} {r S dlo dhi K C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L r S dlo dhi K)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : C₁*E.ρ≤S) :
    ((E.analyticSource p).closedSource ∩ d8InternalAirySectorInterfaces D C₁ E.ρ).Finite := by
  rw [d8InternalAirySectorInterfaces,inter_union_distrib_left]
  exact (E.nativeFrame_realModelAxes_finite_contacts p D hdhi hC hCut).union
    (E.nativeFrame_ownObliques_finite_contacts p D hdhi hC hCut)

end
end Nuttall.DeficitI
