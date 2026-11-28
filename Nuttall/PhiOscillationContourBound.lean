import Nuttall.PhiOscillationCoefficients

namespace Nuttall

/-- A pointwise angular bound retaining the exponential phase margin. -/
theorem norm_phiOscillationAngularIntegrand_le (k : ℕ)
    {y ρ B θ : ℝ} (hy : 0 ≤ y) (hρ : 0 < ρ)
    (hB : -(Complex.exp (circleMap 0 ρ θ)).re ≤ B) :
    ‖phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k‖ ≤
      (2*y^2*Real.exp (9*ρ/4)+3*y*Real.exp (5*ρ/4)) * Real.exp (y*B) / ρ^k := by
  let M := (2*y^2*Real.exp (9*ρ/4)+3*y*Real.exp (5*ρ/4)) * Real.exp (y*B) / ρ^k
  let w := circleMap 0 ρ θ
  have hw : ‖w‖ = ρ := by simp [w, norm_circleMap_zero, abs_of_pos hρ]
  have hre := (Complex.abs_re_le_norm w).trans_eq hw
  have h₉ : ‖Complex.exp (9*w/4)‖ ≤ Real.exp (9*ρ/4) := by
    rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.mul_re]
    norm_num
    linarith only [(abs_le.mp hre).2]
  have h₅ : ‖Complex.exp (5*w/4)‖ ≤ Real.exp (5*ρ/4) := by
    rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.mul_re]
    norm_num
    linarith only [(abs_le.mp hre).2]
  have hexp : ‖Complex.exp (-(y:ℂ)*Complex.exp w)‖ ≤ Real.exp (y*B) := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_neg]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hy)
  have hamp : ‖2*(y:ℂ)^2*Complex.exp (9*w/4)-3*(y:ℂ)*Complex.exp (5*w/4)‖ ≤
      2*y^2*Real.exp (9*ρ/4)+3*y*Real.exp (5*ρ/4) := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hy]
    exact add_le_add (mul_le_mul_of_nonneg_left h₉ (by positivity))
      (mul_le_mul_of_nonneg_left h₅ (by positivity))
  change ‖phiOscillationIntegrand (y:ℂ) w / w^k‖ ≤ M
  rw [phiOscillationIntegrand, norm_div, norm_mul, norm_pow, hw]
  exact div_le_div_of_nonneg_right (mul_le_mul hamp hexp (norm_nonneg _) (by positivity))
    (by positivity)

/-- An upper bound on the real exponent around any positive circle
gives a coefficient bound without a local saddle expansion. -/
theorem norm_phiOscillationCoefficient_le_of_circle_bound (k : ℕ)
    {y ρ B : ℝ} (hy : 0 ≤ y) (hρ : 0 < ρ)
    (hB : ∀ θ : ℝ, -(Complex.exp (circleMap 0 ρ θ)).re ≤ B) :
    ‖phiOscillationCoefficient k (y:ℂ)‖ ≤
      (2*y^2*Real.exp (9*ρ/4)+3*y*Real.exp (5*ρ/4)) * Real.exp (y*B) / ρ^k := by
  let M := (2*y^2*Real.exp (9*ρ/4)+3*y*Real.exp (5*ρ/4)) * Real.exp (y*B) / ρ^k
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 2*Real.pi) (fun θ _ => norm_phiOscillationAngularIntegrand_le k hy hρ (hB θ))
  have hp : 0 < 2*Real.pi := by positivity
  rw [sub_zero, abs_of_pos hp] at hi
  rw [phiOscillationCoefficient_eq_angularIntegral k (y:ℂ) hρ, norm_mul, norm_inv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  change _ ≤ M
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  change (2*Real.pi)⁻¹*(M*(2*Real.pi)) = M
  field_simp

/-- On an interior circle the Cauchy bound includes explicit exponential
decay in the positive real coordinate y. -/
theorem norm_phiOscillationCoefficient_le_inner_circle (k : ℕ)
    {y ρ : ℝ} (hy : 0 ≤ y) (hρ : 0 < ρ) (hR : ρ ≤ Real.pi/2) :
    ‖phiOscillationCoefficient k (y:ℂ)‖ ≤
      (2*y^2*Real.exp (9*ρ/4)+3*y*Real.exp (5*ρ/4)) *
        Real.exp (-(y*(Real.exp (-ρ)*Real.cos ρ))) / ρ^k := by
  rw [← mul_neg]
  apply norm_phiOscillationCoefficient_le_of_circle_bound k hy hρ
  intro θ
  let w := circleMap 0 ρ θ
  have hw : ‖w‖ = ρ := by simp [w, norm_circleMap_zero, abs_of_pos hρ]
  have hre := (Complex.abs_re_le_norm w).trans_eq hw
  have him := (Complex.abs_im_le_norm w).trans_eq hw
  have hcos : Real.cos ρ ≤ Real.cos w.im := by
    rw [← Real.cos_abs w.im]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) him
  have hc : 0 ≤ Real.cos ρ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hR⟩
  have he : Real.exp (-ρ) ≤ Real.exp w.re :=
    Real.exp_le_exp.mpr (abs_le.mp hre).1
  change -(Complex.exp w).re ≤ -(Real.exp (-ρ)*Real.cos ρ)
  rw [Complex.exp_re]
  exact neg_le_neg (mul_le_mul he hcos hc (Real.exp_pos _).le)

#print axioms norm_phiOscillationAngularIntegrand_le
#print axioms norm_phiOscillationCoefficient_le_of_circle_bound
#print axioms norm_phiOscillationCoefficient_le_inner_circle

end Nuttall
