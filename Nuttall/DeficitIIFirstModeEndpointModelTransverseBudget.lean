import Nuttall.DeficitIIFirstModeEndpointHeightMarginFromTransverseWidth
import Nuttall.DeficitILensActualEndpointSupport

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensEndpointAngles LensActualEndpointSupport
noncomputable section

private theorem model_point_re_nonpos {r α : ℝ} (upper : Bool)
    (hr : 0 ≤ r) (ha : 0 ≤ α) (hα : α ≤ Real.pi/3) :
    (lensPoint r upper α).re ≤ 0 := by
  have hc : Real.cos (Real.pi-α) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith only [hα,Real.pi_pos]) (by linarith only [ha,Real.pi_pos])
  have he : (lensPoint r upper α).re = r*Real.cos (Real.pi-α) := by
    simp only [lensPoint,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    cases upper <;> simp [lensAngle,Real.cos_neg]
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hr hc

/-- All three actual model pieces stay left of the imaginary axis
and have width controlled by the collar scale, not by their length. -/
theorem firstMode_endpoint_model_transverse_budget (upper : Bool)
    {ρ c₁ C₁ rExit rEnd : ℝ} (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁)
    (hsmall : 2*c₁ ≤ C₁) (hExit₀ : 0 < rExit) :
    ∀ l ∈ modelSupport ρ c₁ C₁ rExit rEnd upper, l.re ≤ 0 ∧ |l.im| ≤ 2*(C₁*ρ) := by
  have hd := mul_pos hC hρ
  intro l hl
  rcases hl with (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)|⟨r,hr,rfl⟩
  · have hre : lensRay upper r = lensPoint r upper (Real.pi/3) := by
      simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]
    have hR : 0 ≤ r := hExit₀.le.trans hr.1
    rw [hre]
    refine ⟨model_point_re_nonpos upper hR (by positivity [Real.pi_pos]) le_rfl,?_⟩
    calc
      _ ≤ ‖lensPoint r upper (Real.pi/3)‖ := Complex.abs_im_le_norm _
      _ = r := lensPoint_norm r upper _ hR
      _ ≤ 2*(C₁*ρ) := by linarith only [hr.2,hd]
  · have hb := (lensCutoff_bounds ρ C₁ r hd).1
    obtain ⟨hβ,h₁,h₂⟩ := lensBlend_bounds ρ c₁ C₁ r (lensCutoff ρ C₁ r)
      hρ hc hC hsmall hr.1 hb.1 hb.2
    have hR : 0 ≤ r := hd.le.trans hr.1
    change (lensPoint r upper (lensAlpha ρ c₁ C₁ r)).re ≤ 0 ∧
      |(lensPoint r upper (lensAlpha ρ c₁ C₁ r)).im| ≤ 2*(C₁*ρ)
    exact ⟨model_point_re_nonpos upper hR (hβ.le.trans h₁) h₂,
      (Complex.abs_im_le_norm _).trans (by rw [lensPoint_norm r upper _ hR]; exact hr.2)⟩
  · rw [lensHorizontal_re,lensHorizontal_im]
    refine ⟨neg_nonpos.mpr (Real.sqrt_nonneg _),?_⟩
    have hm : 0 ≤ c₁*ρ := mul_nonneg hc.le hρ.le
    have hmc := mul_le_mul_of_nonneg_right hsmall hρ.le
    have he : |lensHeight (c₁*ρ) upper|=c₁*ρ := by cases upper <;> simp [lensHeight,abs_of_nonneg hm]
    rw [he]
    linarith only [hm,hmc,hd]

/-- The literal endpoint model is disjoint from K once the tiny
transverse budget fits the remaining height of the full signed chart. -/
theorem firstMode_endpoint_model_disjoint_of_transverse_budget
    (Q : Scales) (tip upper : Bool) {a b ρ rExit rEnd : ℝ} {χ : ℝ → ℝ}
    {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ Z Z₁ (if tip then 1 else -1))
    (hK : ∀ t∈Icc 0 Q.S, Z (-(t:ℂ))∈curvedCut b χ)
    (hρ : 0 < ρ) (hsmall : 2*Q.c₁ ≤ Q.C₁) (hExit₀ : 0 < rExit)
    (hExit : rExit ≤ Q.C₁*ρ) (hEnd : 2*(Q.C₁*ρ) ≤ rEnd) (hDisk : rEnd ≤ Q.S)
    (hWidth : Q.V*(2*(Q.C₁*ρ)) < Q.my*(Q.S-rEnd)) :
    Disjoint (Z '' modelSupport ρ Q.c₁ Q.C₁ rExit rEnd upper) (curvedCut b χ) := by
  let P := modelSupport ρ Q.c₁ Q.C₁ rExit rEnd upper
  have hCp : 0 < Q.C₁ := by linarith only [Q.c₁_pos,hsmall]
  have hP := (modelSupport_connected_disk_guards upper hρ Q.c₁_pos hCp hsmall
    hExit₀ hExit hEnd hDisk).1
  apply firstMode_endpoint_slit_image_avoids_cut_before_axis_end Q tip C hK P hP
  intro l hl
  obtain ⟨hre,hI⟩ := firstMode_endpoint_model_transverse_budget upper hρ Q.c₁_pos hCp hsmall hExit₀ l hl
  have hRad := (modelSupport_slit_radius upper hρ Q.c₁_pos hCp hsmall hExit₀ hExit hEnd l hl).2.2
  have hre' : -rEnd ≤ l.re := by
    have hh := (Complex.abs_re_le_norm l).trans hRad
    rw [abs_of_nonpos hre] at hh
    linarith only [hh]
  apply firstMode_endpoint_before_axis_of_transverse_width C l (hP hl).1 hre
  exact (mul_le_mul_of_nonneg_left hI Q.V_pos.le).trans_lt
    (hWidth.trans_le (mul_le_mul_of_nonneg_left (by linarith only [hre']) Q.my_pos.le))

end
end Nuttall.DeficitII
