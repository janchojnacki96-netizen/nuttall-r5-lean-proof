import Nuttall.PhiOscillationCoefficients

namespace Nuttall

open Complex MeasureTheory
open scoped ComplexConjugate

/-- For real parameters the angular integrand at the reflected angle is
the conjugate of the original angular integrand. -/
theorem phiOscillation_angular_conj (k : ℕ) (y ρ θ : ℝ) :
    phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ (-θ)) / (circleMap 0 ρ (-θ))^k =
      conj (phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k) := by
  have hz : circleMap 0 ρ (-θ) = conj (circleMap 0 ρ θ) := by
    simp [circleMap_zero, ← Complex.exp_conj, Complex.conj_I, neg_mul, mul_neg]
  rw [hz]
  simp [phiOscillationIntegrand, ← Complex.exp_conj, map_ofNat]

/-- Start the angular coefficient integral at any angle. -/
theorem phiOscillationCoefficient_eq_shifted_angularIntegral (k : ℕ) (y : ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    phiOscillationCoefficient k y =
      (2*(Real.pi:ℂ))⁻¹ * (∫ θ in s..s+2*Real.pi,
        phiOscillationIntegrand y (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k) := by
  have hper : Function.Periodic (fun θ => phiOscillationIntegrand y (circleMap 0 ρ θ) /
      (circleMap 0 ρ θ)^k) (2*Real.pi) :=
    (periodic_circleMap 0 ρ).comp (fun z => phiOscillationIntegrand y z/z^k)
  rw [phiOscillationCoefficient_eq_angularIntegral k y hρ]
  simpa only [zero_add] using congrArg ((2*(Real.pi:ℂ))⁻¹ * ·) (hper.intervalIntegral_add_eq 0 s)

/-- The integral on the reflected window equals the conjugate of the
integral on the original window. -/
theorem phiOscillation_angular_window_conj (k : ℕ) (y ρ l u : ℝ) :
    (∫ θ in -u..-l, phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k) =
      conj (∫ θ in l..u, phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ θ) /
        (circleMap 0 ρ θ)^k) := by
  let f (θ : ℝ) := phiOscillationIntegrand (y:ℂ) (circleMap 0 ρ θ) / (circleMap 0 ρ θ)^k
  change (∫ θ in -u..-l, f θ) = conj (∫ θ in l..u, f θ)
  rw [← intervalIntegral.integral_comp_neg]
  simp_rw [show ∀ θ : ℝ, f (-θ) = conj (f θ) from phiOscillation_angular_conj k y ρ]
  exact conjLIE.toLinearIsometry.intervalIntegral_comp_comm f

/-- A real parameter produces a real Taylor coefficient. -/
theorem phiOscillationCoefficient_im_eq_zero (k : ℕ) (y : ℝ) :
    (phiOscillationCoefficient k (y:ℂ)).im = 0 := by
  let f (θ : ℝ) := phiOscillationIntegrand (y:ℂ) (circleMap 0 1 θ) /
    (circleMap 0 1 θ)^k
  have hI := phiOscillation_angular_window_conj k y 1 (-Real.pi) Real.pi
  rw [neg_neg] at hI
  change (∫ θ in -Real.pi..Real.pi, f θ) = conj (∫ θ in -Real.pi..Real.pi, f θ) at hI
  have hF := phiOscillationCoefficient_eq_shifted_angularIntegral k (y:ℂ)
    (ρ := 1) zero_lt_one (-Real.pi)
  rw [show -Real.pi+2*Real.pi = Real.pi by ring] at hF
  change phiOscillationCoefficient k (y:ℂ) = (2*(Real.pi:ℂ))⁻¹ *
    (∫ θ in -Real.pi..Real.pi, f θ) at hF
  have hIim : (∫ θ in -Real.pi..Real.pi, f θ).im = 0 := by
    have h := congrArg Complex.im hI
    simp only [Complex.conj_im] at h
    linarith
  rw [hF, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero, hIim, mul_zero]

#print axioms phiOscillationCoefficient_im_eq_zero
#print axioms phiOscillation_angular_conj
#print axioms phiOscillationCoefficient_eq_shifted_angularIntegral
#print axioms phiOscillation_angular_window_conj

end Nuttall
