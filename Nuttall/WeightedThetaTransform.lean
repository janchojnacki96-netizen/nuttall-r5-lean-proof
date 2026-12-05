import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

namespace Nuttall

open Complex

private noncomputable def thetaTau (t : ℝ) : UpperHalfPlane :=
  ⟨I*(Real.exp (4*t):ℂ), by
    change 0 < (I*((Real.exp (4*t):ℝ):ℂ)).im
    rw [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,Complex.ofReal_re]
    exact Real.exp_pos _⟩

/-- Jacobi theta with the weight which makes inversion t↦−t even. -/
noncomputable def weightedTheta (t : ℝ) : ℝ :=
  (Real.exp t:ℂ).re * (jacobiTheta (thetaTau t : ℂ)).re

private theorem thetaTau_inv (t : ℝ) :
    ((ModularGroup.S • thetaTau t : UpperHalfPlane) : ℂ) = (thetaTau (-t) : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  change (-(I*(Real.exp (4*t):ℂ)))⁻¹ = I*(Real.exp (4*(-t)):ℂ)
  rw [show (4:ℝ)*(-t) = -(4*t) by ring, Real.exp_neg, Complex.ofReal_inv]
  rw [inv_neg, mul_inv_rev, inv_I]
  ring

private theorem thetaTau_factor (t : ℝ) :
    (-I*(thetaTau t:ℂ))^(1/2:ℂ) = (Real.exp (2*t):ℂ) := by
  have he : -I*(thetaTau t:ℂ) = (Real.exp (4*t):ℂ) := by
    change -I*(I*(Real.exp (4*t):ℂ)) = _
    rw [← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  rw [he, ← show (((1/2:ℝ):ℂ)) = (1/2:ℂ) by push_cast; norm_num,
    ← Complex.ofReal_cpow (Real.exp_pos (4*t)).le]
  congr 1
  rw [Real.rpow_def_of_pos (Real.exp_pos (4*t)),Real.log_exp]
  congr 1
  ring

theorem weightedTheta_even : Function.Even weightedTheta := by
  intro t
  have h := jacobiTheta_S_smul (thetaTau t)
  rw [thetaTau_inv,thetaTau_factor] at h
  have hr := congrArg Complex.re h
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  simp only [weightedTheta,Complex.ofReal_re,hr,← mul_assoc,← Real.exp_add]
  rw [show -t+2*t=t by ring]

private theorem thetaTau_im (t : ℝ) : 0 < (thetaTau t:ℂ).im := (thetaTau t).2


/-- Real Gaussian series for the normalized modular theta. -/
theorem weightedTheta_eq_tsum (t : ℝ) :
    weightedTheta t = Real.exp t *
      (1+2*∑' n : ℕ, Real.exp (-(Real.pi*((n:ℝ)+1)^2*Real.exp (4*t)))) := by
  have h (n : ℕ) :
      Complex.exp (Real.pi*I*((n:ℂ)+1)^2*(thetaTau t:ℂ)) =
        (Real.exp (-(Real.pi*((n:ℝ)+1)^2*Real.exp (4*t))):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    let E : ℂ := ((Real.exp (4*t):ℝ):ℂ)
    change (Real.pi:ℂ)*I*((n:ℂ)+1)^2*(I*E) =
      ((-(Real.pi*((n:ℝ)+1)^2*Real.exp (4*t)):ℝ):ℂ)
    simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
    change _ = -((Real.pi:ℂ)*((n:ℂ)+1)^2*E)
    calc
      _ = I*I*((Real.pi:ℂ)*((n:ℂ)+1)^2*E) := by ring
      _ = _ := by rw [Complex.I_mul_I,neg_one_mul]
  simp only [weightedTheta,jacobiTheta_eq_tsum_nat (thetaTau_im t),
    h,← Complex.ofReal_tsum,Complex.ofReal_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_im]
  norm_num

#print axioms weightedTheta_eq_tsum

#print axioms weightedTheta_even

end Nuttall
