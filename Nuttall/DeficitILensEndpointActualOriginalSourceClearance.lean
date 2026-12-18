import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensEndpointDerivatives
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Nuttall.DeficitIOpenedLipGraphNormalSides
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! A genuine collar or turn model point lies in a left cone.
The same inverse chart certifies that its physical point does
not meet either original Mellin ray. No monotonicity of the
physical ordinate on turning pieces is used. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LensEndpointAngles
open scoped Topology ComplexConjugate

noncomputable section
set_option autoImplicit false

/-- Both model collar directions (α = π/3) and every actual
turn direction (0 < α ≤ π/3) lie in the same strict left half
of the model disk, away from the principal cut. -/
theorem lensPoint_slit_left_cone (side : Bool) {r α : ℝ}
    (hr : 0<r) (hα : 0<α) (hA : α≤Real.pi/3) :
    lensPoint r side α∈Complex.slitPlane ∧
      (lensPoint r side α).re≤ -(‖lensPoint r side α‖/2) := by
  have hNorm := lensPoint_norm r side α hr.le
  have hArg := lensPoint_arg r side α hr hα hA
  have hCos : (1/2:ℝ)≤Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα.le (by linarith [Real.pi_pos]) hA
  have hn : lensPoint r side α≠0 := by
    intro H
    rw [H,norm_zero] at hNorm
    exact hr.ne' hNorm.symm
  have hu : Real.pi-α<Real.pi := sub_lt_self _ hα
  have hneg : -(Real.pi-α)<0 := by linarith [Real.pi_pos]
  constructor
  · rw [Complex.mem_slitPlane_iff_arg,hArg]
    refine ⟨?_,hn⟩
    cases side
    · simpa [lensAngle] using (hneg.trans Real.pi_pos).ne
    · simpa [lensAngle] using hu.ne
  · rw [hNorm]
    have hz : (lensPoint r side α).re= -(r*Real.cos α) := by
      cases side <;> simp [lensPoint,lensAngle,Complex.mul_re,Real.cos_neg,Real.cos_pi_sub,
        ← Complex.ofReal_cos]
    rw [hz]
    linarith only [mul_le_mul_of_nonneg_left hCos hr.le]

/-- Actual transition in the literal same C chart. This obtains
strictly off-slit angles and the cone from the real cutoff,
not from a separate assumed angular clearance. -/
theorem lensTransition_slit_left_cone
    {ρ c₁ C₁ r : ℝ} (B : LensTransitionRange ρ c₁ C₁ r) (side : Bool) :
    lensTransition ρ c₁ C₁ side r∈Complex.slitPlane ∧
      (lensTransition ρ c₁ C₁ side r).re≤ -(‖lensTransition ρ c₁ C₁ side r‖/2) := by
  have hd := mul_pos B.hC B.hρ
  have hr : 0<r := hd.trans_le B.hlo
  have hCut := (lensCutoff_bounds ρ C₁ r hd).1
  have hb := lensBlend_bounds ρ c₁ C₁ r (lensCutoff ρ C₁ r)
    B.hρ B.hc B.hC B.hsmall B.hlo hCut.1 hCut.2
  exact lensPoint_slit_left_cone side hr (hb.1.trans_le hb.2.1) hb.2.2

set_option backward.isDefEq.respectTransparency false in
/-- Quantitative displacement in the actual same inverse chart.
This is the short convex consequence of the already checked
relative error on its derivative. -/
theorem LensCommonCollar.Chart.inverse_linearization_eighth
    {q : Scales} {A l : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (hl : l∈closedBall (0:ℂ) q.S) :
    ‖Z l-A-Z₁ 0*l‖ ≤ (‖Z₁ 0‖/8)*‖l‖ := by
  let G (z : ℂ) := Z z-Z₁ 0*z
  have hS : 0≤q.S := (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le
  have hG (z : ℂ) (hz : z∈closedBall (0:ℂ) q.S) :
      HasDerivWithinAt G (Z₁ z-Z₁ 0) (closedBall (0:ℂ) q.S) z := by
    have hLin : HasDerivAt (fun w : ℂ => Z₁ 0*w) (Z₁ 0) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (Z₁ 0))
    have H := (D.inverse z hz).1.sub hLin
    change HasDerivAt G (Z₁ z-Z₁ 0) z at H
    exact H.hasDerivWithinAt
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG
    D.relativeFirst (convex_closedBall (0:ℂ) q.S) (mem_closedBall_self hS) hl
  have hEq : G l-G 0=Z l-A-Z₁ 0*l := by simp only [G,D.zero,mul_zero,sub_zero]; ring
  simpa only [hEq,sub_zero] using H

/-- On the same actual inverse chart a left-cone point cannot
lie on either original upward vertical Mellin ray. The own
ray is excluded by the signed projection on the center jet;
the opposite ray is too far in the imaginary direction. -/
theorem LensCommonCollar.Chart.model_cone_off_original_rays
    {q : Scales} {A l : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ a b : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ)
    (hA : A=cartPoint a (σ*b)) (hb : 0<b) (hDepth : q.V*q.S≤b)
    (hl : l∈closedBall (0:ℂ) q.S) (h0 : l≠0)
    (hCone : l.re≤ -(‖l‖/2)) :
    Z l∉physicalUpwardRayCarrier a b := by
  let v := Z₁ 0
  let w := Z l
  let e := w-A-v*l
  have hvpos : 0<‖v‖ := by
    have H := D.verticalTarget
    change q.my≤3*‖v‖/8 at H
    linarith only [q.my_pos,H]
  have hlpos := norm_pos_iff.mpr h0
  have hErr : ‖e‖≤(‖v‖/8)*‖l‖ := D.inverse_linearization_eighth hl
  have heR : (conj v*e).re≤‖v‖*((‖v‖/8)*‖l‖) := by
    calc
      (conj v*e).re ≤ ‖conj v*e‖ := Complex.re_le_norm _
      _ = ‖v‖*‖e‖ := by rw [norm_mul,Complex.norm_conj]
      _ ≤ _ := mul_le_mul_of_nonneg_left hErr (norm_nonneg _)
  have hmul : conj v*(v*l)=((‖v‖^2:ℝ):ℂ)*l := by
    rw [←mul_assoc,mul_comm (conj v) v,Complex.mul_conj'] <;> simp only [Complex.ofReal_pow]
  have hRE : (conj v*(w-A)).re=‖v‖^2*l.re+(conj v*e).re := by
    have HE : w-A=v*l+e := by dsimp [e]; ring
    rw [HE,mul_add,Complex.add_re,hmul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hLeft : (conj v*(w-A)).re<0 := by
    have HC := mul_le_mul_of_nonneg_left hCone (sq_nonneg ‖v‖)
    have HS : 0<‖v‖^2*‖l‖ := mul_pos (pow_pos hvpos 2) hlpos
    nlinarith only [hRE,heR,HC,HS]
  have hS : 0≤q.S := (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le
  have hnl : ‖l‖≤q.S := by simpa only [mem_closedBall,dist_zero_right] using hl
  have hDist : ‖w-A‖≤b := by
    have H := D.distortion 0 (mem_closedBall_self hS) l hl
    rw [D.zero,sub_zero] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hnl q.V_pos.le).trans hDepth)
  have hIm : |w.im-A.im|≤b := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w-A)).trans hDist
  have hAi : A.im=σ*b := by rw [hA,cartPoint_im]
  have hAr : A.re=a := by rw [hA,cartPoint_re]
  intro hw
  change w.re=a ∧ (w.im≤ -b ∨ b≤w.im) at hw
  obtain ⟨hwR,hwI⟩ := hw
  let t := σ*(w.im-A.im)
  have ht : 0≤t := by
    have H := abs_le.mp hIm
    rcases D.sign with hs|hs
    · rw [hAi,hs,one_mul] at H
      rcases hwI with hL|hR
      · exfalso
        linarith only [H.1,hL,hb]
      · simpa only [t,hs,one_mul,hAi] using (sub_nonneg.mpr hR : 0≤w.im-b)
    · rw [hAi,hs,neg_one_mul] at H
      rcases hwI with hL|hR
      · simpa only [t,hs,neg_one_mul,hAi,sub_neg_eq_add,neg_nonneg] using
          (by linarith only [hL] : w.im+b≤0)
      · exfalso
        linarith only [H.2,hR,hb]
  have hRadial : w-A=((σ*t:ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · simp [Complex.sub_re,Complex.mul_re,hwR,hAr]
    · rcases D.sign with hs|hs <;> simp [Complex.sub_im,Complex.mul_im,t,hs]
  have hP : (conj v*(w-A)).re=t*(σ*v.im) := by
    rw [hRadial]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have hV : 0≤σ*v.im := (div_nonneg (norm_nonneg _) (by norm_num : (0:ℝ)≤2)).trans D.centerVertical
  rw [hP] at hLeft
  exact (not_lt_of_ge (mul_nonneg ht hV)) hLeft

/-- Original Mellin-source clearance for both ordinary normal
paths through the same regular native bank point. The input
hOffCut is exactly the slit-disk theorem's first projection;
no independent vertical-ray exclusion is assumed. -/
theorem LensCommonCollar.Chart.opened_lip_normal_off_original_source
    {q : Scales} {A l W v : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ a b : ℝ} {χ : ℝ→ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ)
    (hA : A=cartPoint a (σ*b)) (hb : 0<b) (hDepth : q.V*q.S≤b)
    (hl : l∈closedBall (0:ℂ) q.S ∩ Complex.slitPlane)
    (hCone : l.re≤ -(‖l‖/2)) (hW : W=Z l)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hOffCut : Z l∉curvedCut b χ) (s : ℝ) :
    W∉curvedCut b χ ∧ W∉range (physicalMomentPoint a b χ) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), openedLipPhysicalNormal W v s t∉range (physicalMomentPoint a b χ)) := by
  have hRay := D.model_cone_off_original_rays hA hb hDepth hl.1
    (Complex.slitPlane_ne_zero hl.2) hCone
  have hOff : W∉range (physicalMomentPoint a b χ) := by
    rw [hW,physicalMomentPoint_range_eq hEnds]
    exact fun h => h.elim hOffCut hRay
  let P := range (physicalMomentPoint a b χ)
  have ho : IsOpen Pᶜ := (physicalMomentPoint_isClosed_range hχ hEnds).isOpen_compl
  have hnb : Pᶜ∈𝓝 W := ho.mem_nhds hOff
  have hCut : W∉curvedCut b χ := by simpa only [hW] using hOffCut
  exact ⟨hCut,hOff,(openedLipPhysicalNormal_tendsto W v s).eventually hnb⟩

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.lensPoint_slit_left_cone
#print axioms Nuttall.DeficitI.lensTransition_slit_left_cone
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.inverse_linearization_eighth
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.model_cone_off_original_rays
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.opened_lip_normal_off_original_source
