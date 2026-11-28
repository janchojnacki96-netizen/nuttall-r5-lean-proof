import Nuttall.PhiComplexDisk
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Nuttall

open scoped ContDiff

/-- The shifted entire integrand before extracting a Taylor coefficient.
The preprint writes its parameter y as k*a. -/
noncomputable def phiOscillationIntegrand (y w : ℂ) : ℂ :=
  (2*y^2*Complex.exp (9*w/4)-3*y*Complex.exp (5*w/4)) *
    Complex.exp (-y*Complex.exp w)

/-- The degree-k Taylor coefficient of the shifted integrand at zero. -/
noncomputable def phiOscillationCoefficient (k : ℕ) (y : ℂ) : ℂ :=
  iteratedDeriv k (phiOscillationIntegrand y) 0 / (k.factorial : ℂ)

/-- Rescaling a complex displacement by one fourth yields the integrand
with exponentials at rates 9/4 and 5/4. -/
theorem phiComplexSummand_eq_oscillationIntegrand (n : ℕ) (z w : ℂ) :
    phiComplexSummand n (z+(1/4:ℂ)*w) =
      Complex.exp z * phiOscillationIntegrand (phiComplexCoordinate n z) w := by
  have hcoord : phiComplexCoordinate n (z+(1/4:ℂ)*w) =
      phiComplexCoordinate n z * Complex.exp w := by
    simp only [phiComplexCoordinate]
    rw [show 4*(z+(1/4:ℂ)*w) = 4*z+w by ring, Complex.exp_add]
    ring
  unfold phiComplexSummand phiOscillationIntegrand
  dsimp only
  rw [hcoord, Complex.exp_add, show -(phiComplexCoordinate n z * Complex.exp w) =
    -phiComplexCoordinate n z * Complex.exp w by ring]
  have h₁ : Complex.exp (9*w/4) =
      Complex.exp ((1/4:ℂ)*w) * Complex.exp w ^ 2 := by
    rw [show 9*w/4 = (1/4:ℂ)*w+(w+w) by ring, Complex.exp_add, Complex.exp_add, pow_two]
  have h₂ : Complex.exp (5*w/4) =
      Complex.exp ((1/4:ℂ)*w) * Complex.exp w := by
    rw [show 5*w/4 = (1/4:ℂ)*w+w by ring, Complex.exp_add]
  rw [h₁, h₂]
  ring

/-- The exact derivative-to-coefficient identity for one theta summand. -/
theorem iteratedDeriv_phiComplexSummand_eq_oscillationCoefficient (k n : ℕ) (z : ℂ) :
    iteratedDeriv k (phiComplexSummand n) z =
      (4:ℂ)^k * (k.factorial : ℂ) * Complex.exp z *
        phiOscillationCoefficient k (phiComplexCoordinate n z) := by
  let f := phiComplexSummand n
  have hf : ContDiff ℂ k (fun w : ℂ => f (z+w)) := by
    unfold f phiComplexSummand phiComplexCoordinate
    fun_prop
  have hscale : iteratedDeriv k (fun w : ℂ => f (z+(1/4:ℂ)*w)) 0 =
      (1/4:ℂ)^k * iteratedDeriv k f z := by
    have h := congrFun (iteratedDeriv_comp_const_mul hf (1/4:ℂ)) 0
    simpa only [mul_zero, iteratedDeriv_comp_const_add, add_zero] using h
  have he : (fun w : ℂ => f (z+(1/4:ℂ)*w)) =
      (fun w => Complex.exp z * phiOscillationIntegrand (phiComplexCoordinate n z) w) :=
    funext (phiComplexSummand_eq_oscillationIntegrand n z)
  have hg : ContDiffAt ℂ k (phiOscillationIntegrand (phiComplexCoordinate n z)) 0 := by
    unfold phiOscillationIntegrand
    fun_prop
  rw [he, iteratedDeriv_const_mul _ hg] at hscale
  change iteratedDeriv k f z = _
  unfold phiOscillationCoefficient
  have hfct : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hfour : (4:ℂ)^k * (1/4:ℂ)^k = 1 := by
    rw [← mul_pow]; norm_num
  calc
    _ = (4:ℂ)^k * ((1/4:ℂ)^k * iteratedDeriv k f z) := by rw [← mul_assoc, hfour, one_mul]
    _ = _ := by rw [← hscale]; field_simp

/-- Cauchy's representation of the coefficient on any circle of
positive radius, the starting integral for the saddle analysis. -/
theorem phiOscillationCoefficient_eq_circleIntegral (k : ℕ) (y : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    phiOscillationCoefficient k y =
      (2*(Real.pi:ℂ)*Complex.I)⁻¹ *
        circleIntegral (fun w => (w^(k+1))⁻¹ * phiOscillationIntegrand y w) 0 ρ := by
  have hd : Differentiable ℂ (phiOscillationIntegrand y) := by
    unfold phiOscillationIntegrand
    fun_prop
  have h := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hρ k
    (hd.differentiableOn : DifferentiableOn ℂ _ (Metric.closedBall (0:ℂ) ρ))
  simp only [sub_zero, one_div, smul_eq_mul] at h
  rw [h, phiOscillationCoefficient]
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, mul_comm]

/-- The contour integral in angular coordinates, with the factor from
the derivative of the circle map already cancelled. -/
theorem phiOscillationCoefficient_eq_angularIntegral (k : ℕ) (y : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    phiOscillationCoefficient k y =
      (2*(Real.pi:ℂ))⁻¹ *
        (∫ θ : ℝ in 0..2*Real.pi,
          phiOscillationIntegrand y (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k) := by
  rw [phiOscillationCoefficient_eq_circleIntegral k y hρ, circleIntegral]
  have hpoint (θ : ℝ) :
      deriv (circleMap 0 ρ) θ •
        ((circleMap 0 ρ θ ^ (k+1))⁻¹ * phiOscillationIntegrand y (circleMap 0 ρ θ)) =
      Complex.I * (phiOscillationIntegrand y (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k) := by
    have hz : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ.ne'
    rw [deriv_circleMap, smul_eq_mul, pow_succ]
    field_simp
  simp only [hpoint, intervalIntegral.integral_const_mul]
  rw [mul_inv_rev, mul_comm Complex.I⁻¹, mul_assoc, ← mul_assoc Complex.I⁻¹,
    inv_mul_cancel₀ Complex.I_ne_zero, one_mul]

/-- The real part of the exponential is nonnegative on the critical
disc. Its only zeros there are the two imaginary endpoints. -/
theorem phiOscillation_exp_re_nonneg_and_zeros {w : ℂ} (hw : ‖w‖ ≤ Real.pi/2) :
    0 ≤ (Complex.exp w).re ∧
      ((Complex.exp w).re = 0 ↔
        w.re = 0 ∧ (w.im = -(Real.pi/2) ∨ w.im = Real.pi/2)) := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
  rw [Complex.exp_re]
  have hcos : 0 ≤ Real.cos w.im :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hi.1], hi.2⟩
  refine ⟨mul_nonneg (Real.exp_pos _).le hcos, ?_⟩
  rw [mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro h
    have hend : w.im = -(Real.pi/2) ∨ w.im = Real.pi/2 := by
      by_contra! he
      have hp : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo
        ⟨by linarith only [lt_of_le_of_ne hi.1 he.1.symm],
          lt_of_le_of_ne hi.2 he.2⟩
      exact hp.ne' h
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    have hre : w.re^2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      rcases hend with ha | ha <;> rw [ha] at hsq <;> nlinarith only [hsq]
    exact ⟨by simpa only [pow_two, mul_self_eq_zero] using hre, hend⟩
  · rintro ⟨_, ha | ha⟩
    · rw [ha, Real.cos_neg, Real.cos_pi_div_two]
    · rw [ha, Real.cos_pi_div_two]

#print axioms iteratedDeriv_phiComplexSummand_eq_oscillationCoefficient
#print axioms phiOscillationCoefficient_eq_circleIntegral
#print axioms phiOscillationCoefficient_eq_angularIntegral
#print axioms phiOscillation_exp_re_nonneg_and_zeros

end Nuttall
