import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitILensEndpointActualOriginalSourceClearance

/-! The actual endpoint support, including its horizontal part,
stays off both original physical Mellin rays. The cut exclusion is
still the already verified separate same-chart fact. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Metric
open LensCommonCollar LensEndpointAngles LensActualEndpointSupport
open TruncatedDeformation CurvedRoot

set_option autoImplicit false

theorem LensActualEndpointSupport.modelSupport_re_le_neg_half_norm
    (upper : Bool) {ρ c₁ C₁ rExit rEnd : ℝ}
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hExit : 0<rExit) :
    ∀ l∈modelSupport ρ c₁ C₁ rExit rEnd upper, l.re≤ -(‖l‖/2) := by
  intro l hl
  change l∈((lensRay upper '' Icc rExit (C₁*ρ)) ∪
    (lensTransition ρ c₁ C₁ upper '' Icc (C₁*ρ) (2*(C₁*ρ)))) ∪
      (lensHorizontal (c₁*ρ) upper '' Icc (2*(C₁*ρ)) rEnd) at hl
  rcases hl with (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)|⟨r,hr,rfl⟩
  · have hEq : lensRay upper r=lensPoint r upper (Real.pi/3) := by
      simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    rw [hEq]
    exact (lensPoint_slit_left_cone upper (hExit.trans_le hr.1)
      (by positivity [Real.pi_pos]) le_rfl).2
  · exact (lensTransition_slit_left_cone ⟨hρ,hc,hC,hsmall,hr.1,hr.2⟩ upper).2
  · have hd := mul_pos hC hρ
    have hm := mul_pos hc hρ
    have hmd := mul_le_mul_of_nonneg_right hsmall hρ.le
    have hmr : c₁*ρ<r := by nlinarith only [hm,hmd,hr.1]
    have hR : C₁*ρ≤r := by linarith only [hd,hr.1]
    have hRad := lensBlend_bounds ρ c₁ C₁ r 1 hρ hc hC hsmall hR zero_le_one le_rfl
    have hA : Real.arcsin (c₁*ρ/r)≤Real.pi/3 := by
      simpa only [lensBlend_one] using hRad.2.2
    rw [←lensBeta_polar_eq_horizontal _ _ upper hm.le hmr]
    exact (lensPoint_slit_left_cone upper (hm.trans hmr) hRad.1 hA).2

theorem LensCommonCollar.Chart.modelSupport_off_original_mellin_source
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ a b ρ rExit rEnd : ℝ}
    {χ : ℝ→ℝ} (D : Chart Q A F F₁ F₂ Z Z₁ σ) (side : Bool)
    (hA : A=cartPoint a (σ*b)) (hb : 0<b) (hDepth : Q.V*Q.S≤b)
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hExit₀ : 0<rExit) (hExit : rExit≤Q.C₁*ρ)
    (hEnd : 2*(Q.C₁*ρ)≤rEnd) (hDisk : rEnd≤Q.S)
    (hEnds : χ (-b)=a ∧ χ b=a)
    {l : ℂ} (hl : l∈modelSupport ρ Q.c₁ Q.C₁ rExit rEnd side)
    (hK : Z l∉curvedCut b χ) :
    Z l∉range (physicalMomentPoint a b χ) := by
  have hC : 0<Q.C₁ := (by linarith only [Q.c₁_pos] : 0<2*Q.c₁).trans_le hSmall
  have hDiskL := (modelSupport_connected_disk_guards side hρ Q.c₁_pos hC hSmall
    hExit₀ hExit hEnd hDisk).1 hl
  have hCone := modelSupport_re_le_neg_half_norm side hρ Q.c₁_pos hC hSmall hExit₀ l hl
  have hRay := D.model_cone_off_original_rays hA hb hDepth hDiskL.1
    (Complex.slitPlane_ne_zero hDiskL.2) hCone
  rw [physicalMomentPoint_range_eq hEnds]
  exact fun h => h.elim hK hRay

theorem physicalMiddle_off_original_mellin_source_of_offCut
    {a b : ℝ} {χ : ℝ→ℝ} (hEnds : χ (-b)=a ∧ χ b=a)
    {z : ℂ} (hy : z.im∈Ioo (-b) b) (hK : z∉curvedCut b χ) :
    z∉range (physicalMomentPoint a b χ) := by
  rw [physicalMomentPoint_range_eq hEnds]
  intro hz
  rcases hz with hz|hz
  · exact hK hz
  · change z.re=a ∧ (z.im≤ -b ∨ b≤z.im) at hz
    exact hz.2.elim (not_le_of_gt hy.1) (not_le_of_gt hy.2)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.LensActualEndpointSupport.modelSupport_re_le_neg_half_norm
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.modelSupport_off_original_mellin_source
#print axioms Nuttall.DeficitI.physicalMiddle_off_original_mellin_source_of_offCut
