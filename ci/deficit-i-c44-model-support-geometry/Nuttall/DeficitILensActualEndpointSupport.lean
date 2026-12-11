import Nuttall.DeficitILensEndpointJoins

/-! Recovery candidate for the geometric part of the lost ActualEndpointSupport
module. This gives the actual three-piece set, radial range, slit exclusion,
and topological gluing at the two exact joins. It intentionally does not
supply the branch-transport or physical collar seed lemmas of the lost file.
Not compiled in the recovered environment. -/
namespace Nuttall.DeficitI.LensActualEndpointSupport

open Set Complex Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- Reconstructed choice of the same three geometric pieces, with the
ray starting at the actual physical exit radius. -/
def modelSupport (ρ c₁ C₁ rExit rEnd : ℝ) (upper : Bool) : Set ℂ :=
  (lensRay upper '' Icc rExit (C₁*ρ)) ∪
  (lensTransition ρ c₁ C₁ upper '' Icc (C₁*ρ) (2*(C₁*ρ))) ∪
  (lensHorizontal (c₁*ρ) upper '' Icc (2*(C₁*ρ)) rEnd)

private theorem recovery_lensPoint_slit (r α : ℝ) (upper : Bool)
    (hr : 0<r) (ha : 0<α) (hu : α≤Real.pi/3) :
    lensPoint r upper α∈Complex.slitPlane := by
  obtain ⟨hp,hm⟩ := lens_angle_ranges α ha hu
  apply Complex.mem_slitPlane_iff.mpr
  right
  change (lensPoint r upper α).im≠0
  have hi : (lensPoint r upper α).im = r*Real.sin (lensAngle upper α) := by
    simp [lensPoint,Complex.mul_im,Complex.sin_ofReal_re]
  rw [hi]
  cases upper
  · have H := Real.sin_pos_of_pos_of_lt_pi
      (by linarith only [hm.2,Real.pi_pos] : 0 < -(lensAngle false α))
      (by linarith only [hm.1] : -(lensAngle false α) < Real.pi)
    rw [Real.sin_neg] at H
    exact mul_ne_zero hr.ne' (ne_of_lt (neg_pos.mp H))
  · have H := Real.sin_pos_of_pos_of_lt_pi
      (by linarith only [hp.1,Real.pi_pos]) hp.2
    exact mul_ne_zero hr.ne' H.ne'

private theorem recovery_ray_as_point (r : ℝ) (upper : Bool) :
    lensRay upper r=lensPoint r upper (Real.pi/3) := by
  simp [lensRay,lensRayDir,lensPoint,Complex.exp_ofReal_mul_I]

/-- The three support pieces stay off the negative real model ray and
have the exact radial bounds. -/
theorem modelSupport_slit_radius (upper : Bool) {ρ c₁ C₁ rExit rEnd : ℝ}
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hExit₀ : 0<rExit) (hExit : rExit≤C₁*ρ) (hEnd : 2*(C₁*ρ)≤rEnd) :
    ∀ l∈modelSupport ρ c₁ C₁ rExit rEnd upper,
      l∈Complex.slitPlane ∧ ‖l‖∈Icc rExit rEnd := by
  have hd := mul_pos hC hρ
  have hd₂ : C₁*ρ≤2*(C₁*ρ) := by linarith only [hd]
  have hm := mul_pos hc hρ
  have hmd := mul_le_mul_of_nonneg_right hsmall hρ.le
  intro l hl
  change l∈((lensRay upper '' Icc rExit (C₁*ρ)) ∪
    (lensTransition ρ c₁ C₁ upper '' Icc (C₁*ρ) (2*(C₁*ρ)))) ∪
      (lensHorizontal (c₁*ρ) upper '' Icc (2*(C₁*ρ)) rEnd) at hl
  rcases hl with hRT | hH
  · rcases hRT with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · rw [recovery_ray_as_point]
      have hr₀ := hExit₀.trans_le hr.1
      refine ⟨recovery_lensPoint_slit r _ upper hr₀ (by positivity [Real.pi_pos]) le_rfl,?_⟩
      rw [lensPoint_norm r upper _ hr₀.le]
      exact ⟨hr.1,hr.2.trans (hd₂.trans hEnd)⟩
    · let α := lensAlpha ρ c₁ C₁ r
      obtain ⟨ht₀,ht₁⟩ := (lensCutoff_bounds ρ C₁ r hd).1
      obtain ⟨hβ,hba,haU⟩ :=
        lensBlend_bounds ρ c₁ C₁ r (lensCutoff ρ C₁ r) hρ hc hC hsmall hr.1 ht₀ ht₁
      have ha : 0<α := hβ.trans_le hba
      have hr₀ := hd.trans_le hr.1
      change lensPoint r upper α∈Complex.slitPlane ∧ ‖lensPoint r upper α‖∈Icc rExit rEnd
      rw [lensPoint_norm r upper _ hr₀.le]
      exact ⟨recovery_lensPoint_slit r _ upper hr₀ ha haU,⟨hExit.trans hr.1,hr.2.trans hEnd⟩⟩
  · obtain ⟨r,hr,rfl⟩ := hH
    have hmr : c₁*ρ<r := by nlinarith only [hm,hmd,hr.1]
    have hne : (lensHorizontal (c₁*ρ) upper r).im≠0 := by
      rw [lensHorizontal_im]
      cases upper <;> simpa [lensHeight] using hm.ne'
    refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inr hne),?_⟩
    rw [← lensBeta_polar_eq_horizontal _ _ upper hm.le hmr,
      lensPoint_norm r upper _ (hm.trans hmr).le]
    exact ⟨hExit.trans (hd₂.trans hr.1),hr.2⟩

/-- Connectedness is proved at the true joins, not by filling a whole sector. -/
theorem modelSupport_preconnected (upper : Bool) {ρ c₁ C₁ rExit rEnd : ℝ}
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hExit : rExit≤C₁*ρ) (hEnd : 2*(C₁*ρ)≤rEnd) :
    IsPreconnected (modelSupport ρ c₁ C₁ rExit rEnd upper) := by
  let d := C₁*ρ
  let R := lensRay upper '' Icc rExit d
  let T := lensTransition ρ c₁ C₁ upper '' Icc d (2*d)
  let H := lensHorizontal (c₁*ρ) upper '' Icc (2*d) rEnd
  have hd : 0<d := mul_pos hC hρ
  have hd₂ : d≤2*d := by linarith only [hd]
  have hR : IsPreconnected R := isPreconnected_Icc.image _
    (fun r _ => (lensRay_jet upper r).1.continuousAt.continuousWithinAt)
  have hT : IsPreconnected T := isPreconnected_Icc.image _
    (fun r hr => (lensTransition_jet ⟨hρ,hc,hC,hsmall,hr.1,hr.2⟩ upper).1.continuousAt.continuousWithinAt)
  have hm := mul_pos hc hρ
  have hdm := mul_le_mul_of_nonneg_right hsmall hρ.le
  have hH : IsPreconnected H := isPreconnected_Icc.image _ (fun r hr =>
    (lensHorizontal_jet (c₁*ρ) r upper hm.le (by nlinarith only [hm,hdm,hr.1])).1.continuousAt.continuousWithinAt)
  have hRT : (R∩T).Nonempty := by
    refine ⟨lensRay upper d,⟨d,⟨hExit,le_rfl⟩,rfl⟩,⟨d,⟨le_rfl,hd₂⟩,?_⟩⟩
    exact (lensTransition_left_join ρ c₁ C₁ d upper hd le_rfl).1
  have hTH : ((R∪T)∩H).Nonempty := by
    refine ⟨lensHorizontal (c₁*ρ) upper (2*d),Or.inr ⟨2*d,⟨hd₂,le_rfl⟩,?_⟩,
      ⟨2*d,⟨le_rfl,hEnd⟩,rfl⟩⟩
    exact (lensTransition_right_join ⟨hρ,hc,hC,hsmall,hd₂,le_rfl⟩ le_rfl upper).1
  change IsPreconnected ((R∪T)∪H)
  exact IsPreconnected.union' hTH (IsPreconnected.union' hRT hR hT) hH

/-- Exact geometric inputs needed by the separate actual phase bridge.
The disk end and the actual circle-exit radius are hypotheses;
no exterior curve or seam is included in the support. -/
theorem modelSupport_connected_disk_guards (upper : Bool) {ρ c₁ C₁ rExit rEnd S : ℝ}
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hExit₀ : 0<rExit) (hExit : rExit≤C₁*ρ)
    (hEnd : 2*(C₁*ρ)≤rEnd) (hDisk : rEnd≤S) :
    modelSupport ρ c₁ C₁ rExit rEnd upper ⊆ closedBall (0:ℂ) S ∩ Complex.slitPlane ∧
      IsPreconnected (modelSupport ρ c₁ C₁ rExit rEnd upper) ∧
      ∀ t∈Icc (2*(C₁*ρ)) rEnd,
        lensHorizontal (c₁*ρ) upper t∈modelSupport ρ c₁ C₁ rExit rEnd upper := by
  refine ⟨?_,modelSupport_preconnected upper hρ hc hC hsmall hExit hEnd,?_⟩
  · intro l hl
    obtain ⟨hSlit,hRad⟩ :=
      modelSupport_slit_radius upper hρ hc hC hsmall hExit₀ hExit hEnd l hl
    exact ⟨by simpa only [mem_closedBall,dist_zero_right] using hRad.2.trans hDisk,hSlit⟩
  · intro t ht
    exact Or.inr ⟨t,ht,rfl⟩

end

#print axioms Nuttall.DeficitI.LensActualEndpointSupport.modelSupport_slit_radius
#print axioms Nuttall.DeficitI.LensActualEndpointSupport.modelSupport_preconnected
#print axioms Nuttall.DeficitI.LensActualEndpointSupport.modelSupport_connected_disk_guards

end Nuttall.DeficitI.LensActualEndpointSupport
