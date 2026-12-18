import Nuttall.DeficitIActualInsideCutExactNegativeAxis
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Nuttall.DeficitI Complex Set Metric CurvedRoot LensCommonCollar TruncatedDeformation
noncomputable section
set_option maxHeartbeats 4500000

/-- The selected inverse maps the interval from zero to S through a
signed vertical distance of at least my*S. No horizontal sign restriction. -/
theorem firstMode_signed_axis_remaining_height
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ) {t : ℝ} (ht : t∈Icc 0 Q.S) :
    Q.my*(Q.S-t) ≤ (-σ)*((Z (-(Q.S:ℂ))).im-(Z (-(t:ℂ))).im) := by
  let f : ℝ → ℝ := fun t => (-σ)*(Z (-(t:ℂ))).im
  have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hB (t : ℝ) (ht : t∈Icc 0 Q.S) : (-(t:ℂ)) ∈ closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1] using ht.2
  have hF (t : ℝ) (ht : t∈Icc 0 Q.S) : HasDerivAt f (σ*(Z₁ (-(t:ℂ))).im) t := by
    have hc : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 t := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
    have H := (C.inverse _ (hB t ht)).1.comp t hc.neg
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    have H'' : HasDerivAt (fun t : ℝ => (Z (-(t:ℂ))).im) (-(Z₁ (-(t:ℂ))).im) t := by
      simpa only [Function.comp_def,Complex.imCLM_apply,Pi.neg_apply,mul_neg,mul_one,Complex.neg_im] using H'
    simpa only [f,neg_mul_neg] using H''.const_mul (-σ)
  have hDer (t : ℝ) (ht : t∈interior (Icc (0:ℝ) Q.S)) : Q.my≤deriv f t := by
    rw [(hF t (interior_subset ht)).deriv]
    exact C.vertical (hB t (interior_subset ht))
  have hDiff := (convex_Icc (0:ℝ) Q.S).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    hDer t ht Q.S ⟨hS.le,le_rfl⟩ ht.2
  simpa only [f,mul_sub] using hDiff

/-- The full height drop is the special case starting at zero. -/
theorem firstMode_signed_axis_height_drop
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ) :
    Q.my*Q.S ≤ (-σ)*((Z (-(Q.S:ℂ))).im-A.im) := by
  have hs : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  simpa only [sub_zero,Complex.ofReal_zero,neg_zero,C.zero] using
    firstMode_signed_axis_remaining_height C (t:=0) ⟨le_rfl,hs.le⟩

/-- A small signed height margin rules out missed graph points in the
closed disk without assuming uniqueness of the circle intersection. -/
theorem firstMode_closed_cut_eq_negative_axis_of_height_margin
    (Q : Scales) (tip : Bool) {a b ρ : ℝ} {χ : ℝ→ℝ}
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (if tip then b else -b))
      L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hρ : 0<ρ) (hMargin : ρ < Q.my*Q.S)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hCut : Q.C₁*ρ≤Q.S)
    (hK : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ))∈curvedCut b χ) :
    let A := cartPoint a (if tip then b else -b)
    curvedCut b χ ∩ closedBall A ρ =
      d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ closedBall A ρ := by
  intro A
  ext z
  have hSPos : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hCPos : 0<Q.C₁ := (mul_pos (by norm_num : (0:ℝ)<2) hdhi).trans_le hC
  constructor
  · rintro ⟨hz,hbZ⟩
    refine ⟨?_,hbZ⟩
    have hzR : ‖z-A‖≤ρ := by simpa only [mem_closedBall,dist_eq_norm] using hbZ
    have hzC : z∈closedBall A ρ := hbZ
    by_cases hzA : z=A
    · subst z
      refine ⟨⟨0,⟨le_rfl,(mul_pos hCPos hρ).le⟩,?_⟩,hzC⟩
      change D.Z ((-1:ℂ)*((0:ℝ):ℂ))=A
      simpa only [Complex.ofReal_zero,mul_zero] using D.zero
    let σ : ℝ := if tip then 1 else -1
    have him : z.im ≠ A.im := by
      intro he
      apply hzA
      apply Complex.ext
      · have hK0 := (hK 0 ⟨le_rfl,hSPos.le⟩).2
        rw [Complex.ofReal_zero,neg_zero,D.zero] at hK0
        exact hz.2.trans ((congrArg χ he).trans hK0.symm)
      · exact he
    have hDom : z.im ∈ Icc (-b) b := hz.1
    have hDepth : (-σ)*A.im < (-σ)*z.im := by
      cases tip
      · have hb' : z.im ≠ -b := by simpa [A,cartPoint_im] using him
        have hlt : -b < z.im := lt_of_le_of_ne hDom.1 (Ne.symm hb')
        simpa [σ,A,cartPoint_im] using hlt
      · have hb' : z.im ≠ b := by simpa [A,cartPoint_im] using him
        have hlt : z.im < b := lt_of_le_of_ne hDom.2 hb'
        simpa [σ,A,cartPoint_im,neg_lt_neg_iff] using hlt
    have hNorm : |z.im-A.im| ≤ ρ :=
      (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-A) :
        |z.im-A.im| ≤ ‖z-A‖).trans hzR
    have hDrop := firstMode_signed_axis_height_drop C
    have hBefore : (-σ)*z.im < (-σ)*(D.Z (-(Q.S:ℂ))).im := by
      change Q.my*Q.S ≤ (-σ)*((D.Z (-(Q.S:ℂ))).im-A.im) at hDrop
      cases tip
      · simp only [σ,Bool.false_eq_true,ite_false,neg_neg,one_mul] at hDrop ⊢
        linarith only [(abs_le.mp hNorm).2,hDrop,hMargin]
      · simp only [σ,ite_true,neg_one_mul] at hDrop ⊢
        linarith only [(abs_le.mp hNorm).1,hDrop,hMargin]
    obtain ⟨t,ht,htZ,_⟩ := C.actual_cut_lifts_between_endpoint_heights hSPos le_rfl hK hz hDepth hBefore
    have hM : (-(t:ℂ))∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1.le]
      exact ht.2.le
    have hd := (D.distortion 0 (mem_closedBall_self hSPos.le) (-(t:ℂ)) hM).1
    rw [sub_zero,D.zero,htZ,norm_neg,Complex.norm_of_nonneg ht.1.le] at hd
    have hDen : 0<(10/9:ℝ)*dhi := by positivity
    have htB := (div_le_iff₀ hDen).mp (hd.trans hzR)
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


/-- The signed height margin gives the original open-disk carrier. -/
theorem firstMode_inside_cut_eq_negative_axis_of_height_margin
    (Q : Scales) (tip : Bool) {a b ρ : ℝ} {χ : ℝ→ℝ}
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (if tip then b else -b))
      L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hρ : 0<ρ) (hMargin : ρ < Q.my*Q.S)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hCut : Q.C₁*ρ≤Q.S)
    (hK : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ))∈curvedCut b χ) :
    let A := cartPoint a (if tip then b else -b)
    curvedCut b χ ∩ ball A ρ =
      d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ ball A ρ := by
  intro A
  have hc := firstMode_closed_cut_eq_negative_axis_of_height_margin Q tip D C hρ hMargin hdhi hC hCut hK
  ext z
  constructor
  · intro hz
    have hc' : z ∈ curvedCut b χ ∩ closedBall A ρ := ⟨hz.1,ball_subset_closedBall hz.2⟩
    rw [hc] at hc'
    exact ⟨hc'.1,hz.2⟩
  · intro hz
    have hc' : z ∈ d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ closedBall A ρ :=
      ⟨hz.1,ball_subset_closedBall hz.2⟩
    rw [← hc] at hc'
    exact ⟨hc'.1,hz.2⟩

/-- The circle meet is a consequence of the same height margin. -/
theorem firstMode_cut_circle_single_contact_of_height_margin
    (Q : Scales) (tip : Bool) {a b ρ : ℝ} {χ : ℝ→ℝ}
    {L F F₁ F₂ : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a (if tip then b else -b))
      L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hρ : 0<ρ) (hMargin : ρ < Q.my*Q.S)
    (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁) (hCut : Q.C₁*ρ≤Q.S)
    (hK : ∀ t∈Icc 0 Q.S, D.Z (-(t:ℂ))∈curvedCut b χ) :
    let A := cartPoint a (if tip then b else -b)
    ∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-A‖=ρ} = {v} := by
  intro A
  obtain ⟨t,_,ht⟩ := d8InternalAiryUnitAxis_circle_singleton D (-1) (by simp) hρ hdhi hC hCut
  have hc := firstMode_closed_cut_eq_negative_axis_of_height_margin Q tip D C hρ hMargin hdhi hC hCut hK
  refine ⟨D.Z ((-1:ℂ)*(t:ℂ)),?_⟩
  rw [← ht]
  ext z
  constructor
  · intro hz
    have hd : z ∈ closedBall A ρ := by
      rw [mem_closedBall,dist_eq_norm]
      exact (show ‖z-A‖=ρ from hz.2).le
    have h' : z ∈ curvedCut b χ ∩ closedBall A ρ := ⟨hz.1,hd⟩
    rw [hc] at h'
    exact ⟨h'.1,hz.2⟩
  · intro hz
    have hd : z ∈ closedBall A ρ := by
      rw [mem_closedBall,dist_eq_norm]
      exact (show ‖z-A‖=ρ from hz.2).le
    have h' : z ∈ d8InternalAiryUnitAxis D (-1) Q.C₁ ρ ∩ closedBall A ρ := ⟨hz.1,hd⟩
    rw [← hc] at h'
    exact ⟨h'.1,hz.2⟩

end
end Nuttall.DeficitII
