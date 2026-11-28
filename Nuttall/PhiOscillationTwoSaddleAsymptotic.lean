import Nuttall.PhiOscillationUniformContour
import Nuttall.PhiOscillationNormalizedCoefficient

namespace Nuttall

open Complex Filter
open scoped Topology

/-- Uniform two-saddle asymptotic for the real part of a single theta
coefficient on a fixed interval around the critical parameter. -/
theorem phiOscillationCoefficient_two_saddle_asymptotic :
    let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
    ∃ (w : ℂ → ℂ) (τ : ℝ), 0 < τ ∧ AnalyticAt ℂ w 0 ∧
      w 0 = ((Real.pi/2:ℝ):ℂ)*I ∧
      (deriv (phiOscillationSaddleValue w) 0).re = 0 ∧
      (deriv (phiOscillationSaddleValue w) 0).im = -1/(Real.pi/2) ∧
      (deriv (deriv (phiOscillationSaddleValue w)) 0).re = -1/(1+(Real.pi/2)^2) ∧
      (∀ x : ℝ, |x| ≤ τ → (a x:ℂ)*w x*exp (w x) = -1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, |x| ≤ τ →
        let z := 1/(w x)-log (w x)
        let M := (2*(a x:ℂ)^2*exp (9*w x/4))*((2*(Real.pi:ℂ))/(1+w x))^(1/2:ℂ)
        |Real.sqrt (k:ℝ)/((k:ℝ)^2*Real.exp ((k:ℝ)*z.re)) *
            (phiOscillationCoefficient k ((k:ℂ)*(a x:ℂ))).re -
          (exp (I*((k:ℝ)*z.im:ℝ))*M).re/Real.pi| < ε := by
  let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
  obtain ⟨w,A,W,c,δ,γ,τ,hw,hw0,hPRe,hPIm,hPRe₂,hA,hW,hc,hδ,hδ',hsmall,hγ,hτ,hsetup⟩ :=
    exists_phiOscillation_uniform_contour
  refine ⟨w,τ,hτ,hw,hw0,hPRe,hPIm,hPRe₂,fun x hx => (hsetup x hx).2.2.2.2.1, ?_⟩
  intro ε hε
  let B := 2*A^2*Real.exp (9*W/4)+3*A*Real.exp (5*W/4)
  let η := Real.pi*(ε/2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hlocal := tendsto_natCast_atTop_atTop.eventually
    (phiOscillationSaddle_gaussian_neighborhood_asymptotic hA hW hc hδ hδ' hsmall hη)
  have htail0 := (phiOscillation_sqrt_mul_exp_loss_tendsto_zero hγ).const_mul B
  have htail := tendsto_natCast_atTop_atTop.eventually
    (htail0.eventually_lt_const (show B*0 < ε/2 by simpa using half_pos hε))
  filter_upwards [hlocal, htail] with k ⟨hk, hk'⟩ htk
  intro x hx
  rcases hsetup x hx with ⟨hax, hAa, hWw, hq, hs, hsep, hinside, hgap⟩
  have hna : ‖(a x:ℂ)‖ ≤ A := by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hax]
  have hkn : k ≠ 0 := by intro h; simp [h] at hk
  have he := phiOscillationCoefficient_normalized_error_le hkn hax hδ.le hsep hinside hs hgap
    (hk' (a x:ℂ) (w x) hna hWw hq hs).le
  dsimp only at he
  refine he.trans_lt ?_
  have hB : 2*(a x)^2*Real.exp (9*‖w x‖/4)+3*a x*Real.exp (5*‖w x‖/4) ≤ B := by
    have h₁ : Real.exp (9*‖w x‖/4) ≤ Real.exp (9*W/4) := Real.exp_le_exp.mpr (by linarith)
    have h₂ : Real.exp (5*‖w x‖/4) ≤ Real.exp (5*W/4) := Real.exp_le_exp.mpr (by linarith)
    exact add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hax.le hAa _) (by norm_num))
        h₁ (Real.exp_nonneg _) (by positivity))
      (mul_le_mul (mul_le_mul_of_nonneg_left hAa (by norm_num))
        h₂ (Real.exp_nonneg _) (by positivity))
  have hexp : Real.sqrt (k:ℝ)*Real.exp (-(k:ℝ)*γ) = Real.sqrt (k:ℝ)*Real.exp (-((k:ℝ)*γ)) := by
    rw [neg_mul]
  have hB' := mul_le_mul_of_nonneg_right hB
    (show 0 ≤ Real.sqrt (k:ℝ)*Real.exp (-(k:ℝ)*γ) by positivity)
  have hhalf : η/Real.pi = ε/2 := by dsimp [η]; field_simp
  rw [hexp] at hB'
  rw [hhalf, hexp]
  have h := add_lt_add_left (hB'.trans_lt htk) (ε/2)
  rw [show ε/2+ε/2 = ε by ring] at h
  rw [add_comm]
  exact h

#print axioms phiOscillationCoefficient_two_saddle_asymptotic

end Nuttall
