import Nuttall.PhiOscillationContourBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Nuttall

/-- An explicit upper bound for the outer-circle exponent. Only angles
with negative cosine can contribute a positive maximum, forcing the
real coordinate into a shrinking window. -/
theorem phiOscillation_outer_radial_envelope {ρ : ℝ} (hρ : Real.pi/2 ≤ ρ) (θ : ℝ) :
    -(Complex.exp (circleMap 0 ρ θ)).re ≤
      Real.exp (Real.sqrt (ρ^2-(Real.pi/2)^2))*(ρ-Real.pi/2) := by
  let R := Real.pi/2
  let w := circleMap 0 ρ θ
  have hR : 0 < R := by dsimp [R]; positivity
  have hρ0 : 0 ≤ ρ := hR.le.trans hρ
  have hn : ‖w‖ = ρ := by simp [w, norm_circleMap_zero, abs_of_nonneg hρ0]
  have hc : 0 ≤ ρ-R := sub_nonneg.mpr hρ
  change -(Complex.exp w).re ≤ _
  rw [Complex.exp_re]
  by_cases him : |w.im| ≤ R
  · have hcos : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc (abs_le.mp him)
    exact (neg_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) hcos)).trans (by positivity)
  · have him' : R < |w.im| := lt_of_not_ge him
    have hre2 : w.re^2 ≤ ρ^2-R^2 := by
      have h := Complex.sq_norm_sub_sq_im w
      rw [hn] at h
      have hi := pow_le_pow_left₀ hR.le him'.le 2
      rw [sq_abs] at hi
      linarith
    have hre : w.re ≤ Real.sqrt (ρ^2-R^2) :=
      Real.le_sqrt_of_sq_le hre2
    have hb : -Real.cos w.im ≤ ρ-R := by
      have hh := Real.abs_cos_sub_cos_le |w.im| R
      rw [Real.cos_abs, show Real.cos R = 0 from Real.cos_pi_div_two, sub_zero,
        abs_of_nonneg (sub_nonneg.mpr him'.le)] at hh
      exact (neg_le_abs _).trans (hh.trans
        (sub_le_sub_right ((Complex.abs_im_le_norm w).trans_eq hn) R))
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) hc)

/-- For inner circles close to the critical radius the real exponential
is bounded below using a narrow strip at the two critical angles and
a separate positive margin away from that strip. -/
theorem phiOscillation_inner_radial_envelope {ρ h : ℝ} (hρ : 0 < ρ)
    (hR : ρ ≤ Real.pi/2) (hh : 0 ≤ h) (θ : ℝ) :
    min (Real.exp (-h)*Real.cos ρ)
      (Real.exp (-(Real.pi/2))*Real.cos (Real.sqrt ((Real.pi/2)^2-h^2))) ≤
      (Complex.exp (circleMap 0 ρ θ)).re := by
  let R := Real.pi/2
  let w := circleMap 0 ρ θ
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hn : ‖w‖ = ρ := by simp [w, norm_circleMap_zero, abs_of_pos hρ]
  have hIm := (Complex.abs_im_le_norm w).trans_eq hn
  have hRe := (Complex.abs_re_le_norm w).trans_eq hn
  have hcos : 0 ≤ Real.cos w.im := Real.cos_nonneg_of_mem_Icc
    (abs_le.mp (hIm.trans hR))
  change _ ≤ (Complex.exp w).re
  rw [Complex.exp_re]
  by_cases hw : |w.re| ≤ h
  · apply (min_le_left _ _).trans
    have he : Real.exp (-h) ≤ Real.exp w.re := Real.exp_le_exp.mpr (abs_le.mp hw).1
    have hc : Real.cos ρ ≤ Real.cos w.im := by
      rw [← Real.cos_abs w.im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hR]) hIm
    exact mul_le_mul he hc (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hR⟩)
      (Real.exp_nonneg _)
  · apply (min_le_right _ _).trans
    let t := Real.sqrt (R^2-h^2)
    have hR2 : ρ^2 ≤ R^2 := pow_le_pow_left₀ hρ.le hR 2
    have hh2 := pow_le_pow_left₀ hh (lt_of_not_ge hw).le 2
    rw [sq_abs] at hh2
    have him2 : w.im^2 ≤ R^2-h^2 := by
      have hi := Complex.sq_norm_sub_sq_re w
      rw [hn] at hi
      linarith only [hR2, hh2, hi]
    have him : |w.im| ≤ t := by
      apply Real.le_sqrt_of_sq_le
      rwa [sq_abs]
    have ht : t ≤ R := Real.sqrt_le_left hR0 |>.mpr (by linarith [sq_nonneg h])
    have hc : Real.cos t ≤ Real.cos w.im := by
      rw [← Real.cos_abs w.im]
      have hRp : R ≤ Real.pi := by dsimp [R]; linarith [Real.pi_pos]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (ht.trans hRp) him
    have he : Real.exp (-R) ≤ Real.exp w.re := Real.exp_le_exp.mpr (abs_le.mp (hRe.trans hR)).1
    exact mul_le_mul he hc
      (Real.cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr hR0).trans (Real.sqrt_nonneg _), ht⟩)
      (Real.exp_nonneg _)

#print axioms phiOscillation_outer_radial_envelope
#print axioms phiOscillation_inner_radial_envelope

end Nuttall
