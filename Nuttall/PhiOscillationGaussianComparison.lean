import Nuttall.PhiOscillationGaussianLocal

namespace Nuttall

open Complex MeasureTheory Set

/-- Uniform control of the integrated Gaussian approximation on a real
truncation interval. The amplitude error and exponent error are allowed
to vary across the interval. -/
theorem phiOscillation_gaussian_compare {q m : ℂ} {c T B ε η : ℝ}
    {amp err : ℝ → ℂ} (hc : 0 < c) (hq : c ≤ q.re)
    (hamp : Continuous amp) (herr : Continuous err)
    (hB : ‖m‖ ≤ B) (hε : 0 ≤ ε) (hη : η ∈ Icc (0:ℝ) 1)
    (hamp' : ∀ x ∈ Icc (-T) T, ‖amp x-m‖ ≤ ε)
    (herr' : ∀ x ∈ Icc (-T) T, ‖err x‖ ≤ η) :
    ‖(∫ x in Icc (-T) T, amp x*exp (-(q/2)*(x:ℂ)^2+err x)) -
      m*(∫ x in Icc (-T) T, exp (-(q/2)*(x:ℂ)^2))‖ ≤
        (ε+(B+ε)*(2*η))*Real.sqrt (Real.pi/(c/2)) := by
  let z (x : ℝ) := -(q/2)*(x:ℂ)^2
  have hgauss : Integrable fun x : ℝ => Real.exp (-(c/2)*x^2) :=
    integrable_exp_neg_mul_sq (by positivity)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hη0 := hη.1
  have hi : IntegrableOn (fun x => amp x*exp (z x+err x)) (Icc (-T) T) :=
    (show Continuous _ by dsimp [z]; fun_prop).integrableOn_Icc
  have hj : IntegrableOn (fun x => m*exp (z x)) (Icc (-T) T) :=
    (show Continuous _ by dsimp [z]; fun_prop).integrableOn_Icc
  rw [← integral_const_mul, ← integral_sub hi hj, ← integral_gaussian (c/2),
    ← integral_const_mul]
  apply (MeasureTheory.norm_integral_le_of_norm_le (hg := (hgauss.const_mul _).integrableOn)
    ?_).trans
  · apply setIntegral_le_integral (hgauss.const_mul _)
    filter_upwards [] with x
    positivity
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hgm := phiOscillation_gaussian_norm_le (x := x) hq
    have ha : ‖amp x‖ ≤ B+ε := by
      calc
        _ = ‖(amp x-m)+m‖ := by rw [sub_add_cancel]
        _ ≤ ‖amp x-m‖+‖m‖ := norm_add_le _ _
        _ ≤ _ := by linarith [hamp' x hx]
    have hp := phiOscillation_exp_perturbation (z := z x) ((herr' x hx).trans hη.2)
    have hp' : ‖exp (z x + err x) - exp (z x)‖ ≤ (2*η)*Real.exp (-(c/2)*x^2) := by
      rw [← Complex.norm_exp] at hp
      exact hp.trans (mul_le_mul (by linarith [herr' x hx]) hgm (norm_nonneg _) (by positivity))
    rw [show amp x*exp (z x+err x)-m*exp (z x) =
       (amp x-m)*exp (z x)+amp x*(exp (z x+err x)-exp (z x)) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc (B+ε)]
    exact add_le_add (mul_le_mul (hamp' x hx) hgm (norm_nonneg _) hε)
      (mul_le_mul ha hp' (norm_nonneg _) (by positivity))

#print axioms phiOscillation_gaussian_compare

end Nuttall
