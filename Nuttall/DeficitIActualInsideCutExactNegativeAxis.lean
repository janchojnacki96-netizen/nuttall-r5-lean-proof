import Nuttall.DeficitIActualInsideDiskCutNegativeAxisNoReentry
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot LensCommonCollar
noncomputable section

/-- The negative model axis inside either literal Airy disk is
exactly the already present curved cut. A graph atlas must merge
these two descriptions into one artificial edge, not put two
coincident graph edges into a strict-order list. -/
theorem actual_inside_cut_eq_clipped_negative_axis
    (Q : Scales) (tip : Bool) {a b ρ : ℝ} {χ : ℝ→ℝ}
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (if tip then b else -b))
      L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hρ : 0<ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hCut : Q.C₁*ρ≤Q.S)
    (hb : 0<b) (hEnds : χ (-b)=a ∧ χ b=a) (hχ : ContinuousOn χ (Icc (-b) b))
    (hK : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ))∈curvedCut b χ)
    (hSingle : ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v}) :
    let A := cartPoint a (if tip then b else -b)
    curvedCut b χ ∩ ball A ρ =
      d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ ball A ρ := by
  intro A
  ext z
  have hSPos : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hCPos : 0<Q.C₁ := (mul_pos (by norm_num : (0:ℝ)<2) hdhi).trans_le hC
  constructor
  · rintro ⟨hz,hbZ⟩
    refine ⟨?_,hbZ⟩
    have hzR : ‖z-A‖<ρ := by simpa only [mem_ball,dist_eq_norm] using hbZ
    have hzC : z∈closedBall A ρ := ball_subset_closedBall hbZ
    by_cases hzA : z=A
    · subst z
      refine ⟨⟨0,⟨le_rfl,(mul_pos hCPos hρ).le⟩,?_⟩,hzC⟩
      change D.Z ((-1:ℂ)*((0:ℝ):ℂ))=A
      simpa only [Complex.ofReal_zero,mul_zero] using D.zero
    obtain ⟨t,ht,htZ,_⟩ := actual_inside_disk_cut_negative_axis_of_single_contact
      tip C hρ hR hS hb hEnds hχ hK hz hzR hzA hSingle
    have hM : (-(t:ℂ))∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1.le]
      exact ht.2.le
    have hd := (D.distortion 0 (mem_closedBall_self hSPos.le) (-(t:ℂ)) hM).1
    rw [sub_zero,D.zero,htZ,norm_neg,Complex.norm_of_nonneg ht.1.le] at hd
    have hDen : 0<(10/9:ℝ)*dhi := by positivity
    have htB := (div_le_iff₀ hDen).mp (hd.trans hzR.le)
    have hGrow : (10/9:ℝ)*dhi≤Q.C₁ := by linarith only [hdhi,hC]
    have htCap : t≤Q.C₁*ρ := by
      have hMul := mul_le_mul_of_nonneg_right hGrow hρ.le
      rw [mul_comm ρ ((10/9:ℝ)*dhi)] at htB
      exact htB.trans hMul
    exact ⟨⟨t,⟨ht.1.le,htCap⟩,by
      change D.Z ((-1:ℂ)*(t:ℂ))=z
      simpa only [neg_one_mul] using htZ⟩,hzC⟩
  · rintro ⟨⟨⟨t,ht,he⟩,_⟩,hbZ⟩
    refine ⟨?_,hbZ⟩
    change D.Z ((-1:ℂ)*(t:ℂ))=z at he
    rw [neg_one_mul] at he
    rw [←he]
    exact hK t ⟨ht.1,ht.2.trans hCut⟩

/-- The three actual artificial Airy interfaces not already represented
by the old cut. They are stored with the same selected inverse chart. -/
def actualInternalAiryOffCutInterfaces
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) (C₁ ρ : ℝ) : Set ℂ :=
  d8InternalAiryUnitAxis D 1 C₁ ρ ∪
    (d8InternalAiryOblique D false C₁ ρ ∪ d8InternalAiryOblique D true C₁ ρ)

/-- Replacing four internal arcs and the existing curved cut by
three arcs and the cut does not change the physical exceptional set
in the strict disk. Circle contact levels stay separate. -/
theorem actual_internalAiry_offCut_interfaces_reduce_open_disk
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ b : ℝ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hAxis : curvedCut b χ ∩ ball A ρ =
      d8InternalAiryUnitAxis D (-1) C₁ ρ ∩ ball A ρ) :
    (curvedCut b χ ∪ d8InternalAirySectorInterfaces D C₁ ρ) ∩ ball A ρ =
      (curvedCut b χ ∪ actualInternalAiryOffCutInterfaces D C₁ ρ) ∩ ball A ρ := by
  ext z
  constructor
  · rintro ⟨hz,hb⟩
    rcases hz with hK|((hPos|hNeg)|(hL|hR))
    · exact ⟨Or.inl hK,hb⟩
    · exact ⟨Or.inr (Or.inl hPos),hb⟩
    · have hh : z ∈ d8InternalAiryUnitAxis D (-1) C₁ ρ ∩ ball A ρ := ⟨hNeg,hb⟩
      rw [←hAxis] at hh
      exact ⟨Or.inl hh.1,hb⟩
    · exact ⟨Or.inr (Or.inr (Or.inl hL)),hb⟩
    · exact ⟨Or.inr (Or.inr (Or.inr hR)),hb⟩
  · rintro ⟨hz,hb⟩
    rcases hz with hK|(hPos|(hL|hR))
    · exact ⟨Or.inl hK,hb⟩
    · exact ⟨Or.inr (Or.inl (Or.inl hPos)),hb⟩
    · exact ⟨Or.inr (Or.inr (Or.inl hL)),hb⟩
    · exact ⟨Or.inr (Or.inr (Or.inr hR)),hb⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_offCut_interfaces_reduce_open_disk

#print axioms Nuttall.DeficitI.actual_inside_cut_eq_clipped_negative_axis
