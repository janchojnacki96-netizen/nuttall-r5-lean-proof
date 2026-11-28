import Nuttall.PhiOscillationSaddlePhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Nuttall

open Complex Filter
open scoped Topology

/-- At the upper saddle w₀=iπ/2, the real exponent is stationary
to first order, and the two derivatives used in the sign count are exact. -/
theorem exists_phiOscillationCriticalSaddle :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 = ((Real.pi/2:ℝ):ℂ)*I ∧
      (∀ᶠ x : ℂ in 𝓝 0, w x*exp (w x) = -((Real.pi/2:ℝ):ℂ)*exp (-x)) ∧
      (deriv (phiOscillationSaddleValue w) 0).re = 0 ∧
      (deriv (phiOscillationSaddleValue w) 0).im = -1/(Real.pi/2) ∧
      (deriv (deriv (phiOscillationSaddleValue w)) 0).re = -1/(1+(Real.pi/2)^2) := by
  let R : ℝ := Real.pi/2
  let w₀ : ℂ := (R:ℂ)*I
  have hR : 0 < R := by dsimp [R]; positivity
  have hre : w₀.re = 0 := by simp [w₀, Complex.mul_re]
  have him : w₀.im = R := by simp [w₀, Complex.mul_im]
  have h₁ : 1+w₀ ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    simp [hre] at e
  have hslit : w₀ ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (him.symm ▸ hR.ne'))
  have hexp : exp w₀ = I := by
    simp only [w₀, R, Complex.ofReal_div, Complex.ofReal_ofNat, exp_pi_div_two_mul_I]
  have hwexp : w₀*exp w₀ = -(R:ℂ) := by
    rw [hexp, show w₀ = (R:ℂ)*I from rfl, mul_assoc, I_mul_I, mul_neg_one]
  obtain ⟨w, ha, hw, he, hd⟩ := exists_phiOscillationSaddleBranch w₀ h₁
  have ⟨hp, hpp⟩ := phiOscillationSaddleValue_derivatives_at_zero ha
    (by rwa [hw]) (by rwa [hw]) he (by rwa [hw])
  rw [hw] at hp hpp
  refine ⟨w, ha, hw, he.mono (fun x hx => hwexp ▸ hx), ?_, ?_, ?_⟩
  · rw [hp, inv_re, hre, zero_div]
  · rw [hp, inv_im, normSq_apply, hre, him]
    change -R/(0*0+R*R) = -1/R
    field_simp [hR.ne'] <;> ring
  · rw [hpp, inv_re, normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, hre, him, add_zero, zero_add, zero_mul,
      zero_sub, mul_one]
    change -(R*R)/((-(R*R))*(-(R*R))+R*R) = -1/(1+R^2)
    have hden : (-(R*R))*(-(R*R))+R*R ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hR hR)).ne'
    field_simp
    ring

#print axioms exists_phiOscillationCriticalSaddle

end Nuttall
