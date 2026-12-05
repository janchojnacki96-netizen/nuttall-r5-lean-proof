import Nuttall.PhiComplexDisk

namespace Nuttall

/-- The factor left after removing the oscillatory part of the Gaussian
coordinate stays in the half-plane Re X ≥ ‖X‖/2 on the witness strip. -/
theorem pointWitness_complexCoordinate_bounds (n : ℕ) {z : ℂ}
    (hz : |z.im| ≤ 1/4) :
    let y := (n:ℝ)^2*Real.pi*Real.exp (4*z.re)
    ‖phiComplexCoordinate n z‖ = y ∧ y/2 ≤ (phiComplexCoordinate n z).re := by
  let a := (n:ℝ)^2*Real.pi
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hx : phiComplexCoordinate n z = (a:ℂ)*Complex.exp (4*z) := by
    unfold phiComplexCoordinate a
    push_cast <;> rfl
  have hR : (4:ℂ).re = 4 := by norm_num
  have hI : (4:ℂ).im = 0 := by norm_num
  have harg : |4*z.im| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    linarith only [hz]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) harg 2
  rw [sq_abs] at hsq
  have hcos : (1:ℝ)/2 ≤ Real.cos (4*z.im) := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x := 4*z.im),hsq]
  change ‖phiComplexCoordinate n z‖ = a*Real.exp (4*z.re) ∧
    (a*Real.exp (4*z.re))/2 ≤ (phiComplexCoordinate n z).re
  rw [hx]
  constructor
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,Complex.norm_exp]
    simp only [Complex.mul_re,hR,hI,zero_mul,sub_zero]
  · rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re]
    simp only [Complex.mul_re,Complex.mul_im,hR,hI,zero_mul,sub_zero,add_zero]
    calc
      _ = (a*Real.exp (4*z.re))*(1/2) := by ring
      _ ≤ (a*Real.exp (4*z.re))*Real.cos (4*z.im) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = _ := by ring

/-- Double-exponential suppression of each entire summand on the
complex line |Im z| ≤ 1/4. The estimate holds for every real part,
and can be summed geometrically on the right half-strip. -/
theorem pointWitness_complexSummand_norm_le_strip (n : ℕ) {z : ℂ}
    (hz : |z.im| ≤ 1/4) :
    ‖phiComplexSummand n z‖ ≤
      76*Real.exp (z.re-(n:ℝ)^2*Real.pi*Real.exp (4*z.re)/4) := by
  let y := (n:ℝ)^2*Real.pi*Real.exp (4*z.re)
  let X := phiComplexCoordinate n z
  have hy : 0 ≤ y := by dsimp [y]; positivity
  obtain ⟨hn,hX⟩ := pointWitness_complexCoordinate_bounds n hz
  change ‖X‖ = y at hn
  change y/2 ≤ X.re at hX
  have hpoly : ‖2*X^2-3*X‖ ≤ 2*y^2+3*y := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul,norm_pow,Complex.norm_ofNat,hn,le_refl]
  have h1 := Real.pow_div_factorial_le_exp (y/4) (by positivity) 1
  have h2 := Real.pow_div_factorial_le_exp (y/4) (by positivity) 2
  have hP : 2*y^2+3*y ≤ 76*Real.exp (y/4) := by
    norm_num [Nat.factorial] at h1 h2
    linarith only [h1,h2]
  have he : ‖Complex.exp (-X)‖ ≤ Real.exp (-y/2) := by
    rw [Complex.norm_exp,Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith only [hX])
  change ‖Complex.exp z*(2*X^2-3*X)*Complex.exp (-X)‖ ≤ 76*Real.exp (z.re-y/4)
  simp only [norm_mul,Complex.norm_exp z]
  calc
    _ ≤ Real.exp z.re*(76*Real.exp (y/4))*Real.exp (-y/2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hpoly.trans hP) (Real.exp_pos _).le) he
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show z.re-y/4 = z.re+y/4+(-y/2) by ring,Real.exp_add,Real.exp_add]
      ring

#print axioms pointWitness_complexCoordinate_bounds
#print axioms pointWitness_complexSummand_norm_le_strip

end Nuttall
