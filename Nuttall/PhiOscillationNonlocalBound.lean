import Nuttall.PhiOscillationFixedContours

namespace Nuttall

open Complex

/-- A pointwise upper bound for the Cauchy phase, including the logarithm
of the radius, yields a bound in the normalization used for theta sums. -/
theorem norm_phiOscillationCoefficient_le_of_phase_bound {k : ℕ} {a ρ H : ℝ}
    (hk : k ≠ 0) (ha : 0 < a) (hρ : 0 < ρ)
    (hH : ∀ θ : ℝ, -a*(exp (circleMap 0 ρ θ)).re - Real.log ρ ≤ H) :
    ‖phiOscillationCoefficient k ((k:ℂ)*(a:ℂ))‖ ≤
      (2*Real.exp (9*ρ/4)+3*Real.exp (5*ρ/4))*(k:ℝ)^2*(1+a)^2*
        Real.exp ((k:ℝ)*H) := by
  let B := (H+Real.log ρ)/a
  have hb (θ : ℝ) : -(exp (circleMap 0 ρ θ)).re ≤ B :=
    (le_div_iff₀ ha).mpr (by linarith only [hH θ])
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  have hn := norm_phiOscillationCoefficient_le_of_circle_bound k
    (y := (k:ℝ)*a) (by positivity) hρ hb
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at hn
  have hphase : ((k:ℝ)*a)*B = (k:ℝ)*H+(k:ℝ)*Real.log ρ := by
    unfold B
    field_simp [ha.ne']
  have hexp : Real.exp ((k:ℝ)*a*B)/ρ^k = Real.exp ((k:ℝ)*H) := by
    rw [hphase, Real.exp_add, Real.exp_nat_mul (Real.log ρ) k, Real.exp_log hρ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hρ.ne')]
  rw [mul_div_assoc, hexp] at hn
  have ha2 : a^2 ≤ (1+a)^2 := pow_le_pow_left₀ ha.le (by linarith) 2
  have ha1 : a ≤ (1+a)^2 := by nlinarith [sq_nonneg a]
  have hk2 : (k:ℝ) ≤ (k:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_right hk1 hk0
    simpa [pow_two] using h
  have hp₁ := mul_le_mul_of_nonneg_right ha2 (sq_nonneg (k:ℝ))
  have hp₂ := mul_le_mul hk2 ha1 ha.le (sq_nonneg (k:ℝ))
  have h1 := mul_le_mul_of_nonneg_right hp₁
    (show 0 ≤ 2*Real.exp (9*ρ/4) by positivity)
  have h2 := mul_le_mul_of_nonneg_right hp₂
    (show 0 ≤ 3*Real.exp (5*ρ/4) by positivity)
  refine hn.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
  nlinarith only [h1,h2]

/-- Uniform nonlocal bounds for the coefficient on both sides of the
local saddle range, with one common exponential margin at the thresholds. -/
theorem exists_phiOscillation_nonlocal_bounds {aLo aHi : ℝ}
    (hLo : aLo < 1/(Real.pi/2)) (hHi : 1/(Real.pi/2) < aHi) :
    ∃ C γ β : ℝ, 0 < C ∧ 0 < γ ∧ 0 < β ∧
      (∀ k : ℕ, k ≠ 0 → ∀ a : ℝ, 0 < a → a ≤ aLo →
        ‖phiOscillationCoefficient k ((k:ℂ)*(a:ℂ))‖ ≤
          C*(k:ℝ)^2*(1+a)^2*Real.exp ((k:ℝ)*(-Real.log (Real.pi/2)-γ))) ∧
      (∀ k : ℕ, k ≠ 0 → ∀ a : ℝ, 0 < a → aHi ≤ a →
        ‖phiOscillationCoefficient k ((k:ℂ)*(a:ℂ))‖ ≤ C*(k:ℝ)^2*(1+a)^2*
          Real.exp ((k:ℝ)*(-Real.log (Real.pi/2)-γ-β*(a-aHi)))) := by
  obtain ⟨⟨ρo,γo,hρo,hγo,hout⟩,⟨ρi,γi,β,hρi,hρi',hγi,hβ,hin⟩⟩ :=
    exists_phiOscillation_fixed_contours hLo hHi
  let M (ρ : ℝ) := 2*Real.exp (9*ρ/4)+3*Real.exp (5*ρ/4)
  let C := max (M ρo) (M ρi)
  let γ := min γo γi
  have hC : 0 < C := (show 0 < M ρo by unfold M; positivity).trans_le (le_max_left _ _)
  have hγ : 0 < γ := lt_min hγo hγi
  have hγo' : γ ≤ γo := min_le_left _ _
  have hγi' : γ ≤ γi := min_le_right _ _
  refine ⟨C,γ,β,hC,hγ,hβ,?_,?_⟩
  · intro k hk a ha ham
    have hro : 0 < ρo := Real.pi_div_two_pos.trans hρo
    have hb := norm_phiOscillationCoefficient_le_of_phase_bound hk ha hro
      (H := -Real.log (Real.pi/2)-γ) (fun θ => (hout a ha.le ham θ).trans (by linarith))
    exact hb.trans (by gcongr; exact le_max_left _ _)
  · intro k hk a ha ham
    have hb := norm_phiOscillationCoefficient_le_of_phase_bound hk ha hρi
      (H := -Real.log (Real.pi/2)-γ-β*(a-aHi)) (fun θ => (hin a ham θ).trans (by linarith))
    exact hb.trans (by gcongr; exact le_max_right _ _)

#print axioms norm_phiOscillationCoefficient_le_of_phase_bound
#print axioms exists_phiOscillation_nonlocal_bounds

end Nuttall
