import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitICauchyActualChartOutwardAngle
import Nuttall.DeficitICauchyActualStoppedHOutwardChart

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles LensEndpointActualExit LensHorizontalOverlap
noncomputable section

set_option maxHeartbeats 2400000 in
/-- The old original vertical piece from the tip to its own circle
does not meet any of the four internal Airy axes except at the tip.
This is the actual forward-chart signed angle on the full chosen
radius, not a generic finite-intersections assertion. -/
theorem actual_internalAiry_outgoing_original_segment_no_contact
    (Q : Scales) (tip : Bool) {A : ℂ} {L F F₁ F₂ : ℂ→ℂ} {dlo dhi ρ μ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ (sideSign tip))
    (hρ : 0<ρ) (hμ : 0<μ) (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re)
    (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)<μ/Q.V)
    (hCut : Q.C₁*ρ≤Q.S) {t : ℝ} (ht : t∈Ioc 0 ρ) :
    A+((sideSign tip*t:ℝ):ℂ)*I ∉ d8InternalAirySectorInterfaces D Q.C₁ ρ := by
  let σ := sideSign tip
  let z := A+((σ*t:ℝ):ℂ)*I
  change z∉d8InternalAirySectorInterfaces D Q.C₁ ρ
  have hZ : z-A=((σ*t:ℝ):ℂ)*I := by dsimp only [z]; ring
  have hσ : |σ|=1 := by cases tip <;> simp [σ,sideSign]
  have hNorm : ‖z-A‖=t := by
    rw [hZ,Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,hσ,one_mul,abs_of_pos ht.1]
  have hz : z∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm,hNorm]
    linarith only [hR,hρ,ht.2]
  have hModel : F z∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    have hh := C.forward_norm_le_dist_tip hz
    rw [hNorm] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith only [hρ,ht.2] : t≤2*ρ) Q.U_pos.le).trans hS)
  have hRe : 0<(F z).re := (C.outward_vertical_forward_re ht.1 hZ hz hModel).2
  have hT : t∈Ioo 0 (2*ρ) := ⟨ht.1,by linarith only [hρ,ht.2]⟩
  have hIm : (F z).im≠0 := by
    have hI : σ*(F z).im<0 := C.outward_vertical_signed_im_negative hμ hAxis hR hSmall hT
    intro hi
    rw [hi,mul_zero] at hI
    exact (lt_irrefl _) hI
  have core (dir : ℂ) (hDir : ‖dir‖=1)
      (hA : z∈d8InternalAiryUnitAxis D dir Q.C₁ ρ) :
      ∃ u : ℝ, 0 < u ∧ F z=dir*(u:ℂ) := by
    obtain ⟨⟨u,hu,he⟩,_⟩ := hA
    change D.Z (dir*(u:ℂ))=z at he
    have hM : dir*(u:ℂ)∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_mul,hDir,one_mul,Complex.norm_of_nonneg hu.1]
      exact hu.2.trans hCut
    have H : F z=dir*(u:ℂ) := by rw [←he]; exact C.right _ hM
    have hp : 0<u := by
      by_contra! hN
      have hEq : u=0 := le_antisymm hN hu.1
      rw [hEq,Complex.ofReal_zero,mul_zero] at H
      rw [H,Complex.zero_re] at hRe
      exact (lt_irrefl _) hRe
    exact ⟨u,hp,H⟩
  have hReal (dir : ℂ) (hD : ‖dir‖=1) (hI : dir.im=0) :
      z∉d8InternalAiryUnitAxis D dir Q.C₁ ρ := by
    intro hz'
    obtain ⟨u,_,he⟩ := core dir hD hz'
    apply hIm
    rw [he,Complex.mul_im,hI,Complex.ofReal_im,mul_zero,zero_mul,add_zero]
  have hOb (bank : Bool) : z∉d8InternalAiryOblique D bank Q.C₁ ρ := by
    rw [d8InternalAiryOblique_eq_unitAxis]
    intro hz'
    obtain ⟨u,hu,he⟩ := core _ (cauchyAiryLensDirection_unit bank) hz'
    rw [airyDirection_mul_eq_lensRay] at he
    have hRP : lensRay bank u=lensPoint u bank (Real.pi/3) := by
      simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    have hA : (F z).arg=lensAngle bank (Real.pi/3) := by
      rw [he,hRP]
      exact lensPoint_arg u bank (Real.pi/3) hu (by positivity) le_rfl
    have hN := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hRe))
    cases bank <;> simp only [lensAngle,Bool.false_eq_true,ite_false,ite_true] at hA <;>
      linarith only [hA,hN.1,hN.2,Real.pi_pos]
  rintro ((hl|hr)|(hl|hr))
  · exact hReal 1 (by simp) (by simp) hl
  · exact hReal (-1) (by simp) (by simp) hr
  · exact hOb false hl
  · exact hOb true hr

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_outgoing_original_segment_no_contact
