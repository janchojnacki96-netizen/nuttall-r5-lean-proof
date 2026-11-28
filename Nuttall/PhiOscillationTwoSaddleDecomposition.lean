import Nuttall.PhiOscillationTwoWindows
import Nuttall.PhiOscillationSaddleWindowFactor
import Nuttall.PhiOscillationComplementIntegral

namespace Nuttall

open Complex MeasureTheory Set

/-- Exact two-saddle decomposition with a bound on the complementary error
when the real exponent on the remaining angles is at most H. -/
theorem phiOscillationCoefficient_two_saddle_decomposition {k : ℕ} {a δ H : ℝ} {w : ℂ}
    (hk : k ≠ 0) (ha : 0 < a) (hδ : 0 ≤ δ) (hsep : δ < w.arg)
    (hinside : w.arg+δ ≤ Real.pi) (hs : (a:ℂ)*w*exp w = -1)
    (hH : ∀ θ ∈ Icc (-Real.pi) Real.pi \
        (Icc (w.arg-δ) (w.arg+δ) ∪ Icc (-(w.arg+δ)) (-(w.arg-δ))),
        -a*(exp (circleMap 0 ‖w‖ θ)).re ≤ H) :
    let J := ∫ v in -δ..δ, phiOscillationSaddleAmplitude (k:ℝ) (a:ℂ) w v *
      exp ((k:ℂ)*(phiOscillationAngularPhase (a:ℂ) w (v:ℂ)-
        phiOscillationAngularPhase (a:ℂ) w 0))
    ∃ E : ℂ,
      phiOscillationCoefficient k ((k:ℂ)*(a:ℂ)) =
        (Real.pi:ℂ)⁻¹ * ((((k:ℂ)^2*exp ((k:ℂ)*(1/w-log w)))*J).re:ℂ) + E ∧
      ‖E‖ ≤ (2*((k:ℝ)*a)^2*Real.exp (9*‖w‖/4)+3*((k:ℝ)*a)*Real.exp (5*‖w‖/4)) *
        Real.exp ((k:ℝ)*H)/‖w‖^k := by
  let K := Icc (-Real.pi) Real.pi \
    (Icc (w.arg-δ) (w.arg+δ) ∪ Icc (-(w.arg+δ)) (-(w.arg-δ)))
  let J := ∫ v in -δ..δ, phiOscillationSaddleAmplitude (k:ℝ) (a:ℂ) w v *
    exp ((k:ℂ)*(phiOscillationAngularPhase (a:ℂ) w (v:ℂ)-
      phiOscillationAngularPhase (a:ℂ) w 0))
  let Jc := ∫ θ in K, phiOscillationIntegrand (((k:ℝ)*a:ℝ):ℂ) (circleMap 0 ‖w‖ θ) /
    (circleMap 0 ‖w‖ θ)^k
  have hρ : 0 < ‖w‖ := norm_pos_iff.2 (by intro h; simp [h] at hs)
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change ∃ E : ℂ, _ = (Real.pi:ℂ)⁻¹*
    ((((k:ℂ)^2*exp ((k:ℂ)*(1/w-log w)))*J).re:ℂ)+E ∧ _
  refine ⟨(2*(Real.pi:ℂ))⁻¹*Jc, ?_, ?_⟩
  · have hparts := phiOscillationCoefficient_two_windows k ((k:ℝ)*a) hρ hsep hinside hδ
    simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at hparts
    rw [hparts, phiOscillation_angular_window_factor δ hk hs]
    have hcast : (((k:ℝ)*a:ℝ):ℂ) = (k:ℂ)*(a:ℂ) := by push_cast; rfl
    simp only [Jc, hcast, J]
    field_simp
    ring
  · have hC := norm_phiOscillationAngularIntegral_le k ha hρ
      (show K ⊆ Icc (-Real.pi) Real.pi from sdiff_subset) hH
    rw [norm_mul, norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact (mul_le_mul_of_nonneg_left hC (by positivity)).trans_eq (by
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 2*Real.pi ≠ 0), one_mul])

#print axioms phiOscillationCoefficient_two_saddle_decomposition

end Nuttall
