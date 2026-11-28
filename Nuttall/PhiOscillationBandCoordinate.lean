import Nuttall.PhiOscillationCoefficients

namespace Nuttall

open Complex

/-- At the n-th band the j-th theta coordinate is scaled by the exact
square ratio (j/n)². The formula also includes the zero index. -/
theorem phiComplexCoordinate_at_band {k n j : ℕ} {a₀ x : ℝ}
    (hk : 0 < k) (hn : 0 < n) (ha₀ : 0 < a₀) :
    let s := Real.log ((k:ℝ)*a₀/(Real.pi*(n:ℝ)^2))
    phiComplexCoordinate j (((s+x)/4:ℝ):ℂ) =
      (k:ℂ)*((a₀*Real.exp x*((j:ℝ)/(n:ℝ))^2:ℝ):ℂ) := by
  let p := (k:ℝ)*a₀/(Real.pi*(n:ℝ)^2)
  have hp : 0 < p := by
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold p
    positivity
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpc : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change phiComplexCoordinate j (((Real.log p+x)/4:ℝ):ℂ) = _
  rw [phiComplexCoordinate, show 4*((((Real.log p+x)/4:ℝ):ℂ)) =
    ((Real.log p+x:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_add, Real.exp_log hp]
  unfold p
  push_cast
  field_simp [hnc,hpc]

/-- The logarithmic saddle parameter for any strictly positive index
rewrites as the same exact square ratio. -/
theorem phiOscillation_shifted_parameter_eq {a₀ x : ℝ} {n j : ℕ}
    (hn : 0 < n) (hj : 0 < j) :
    a₀*Real.exp (x+2*Real.log ((j:ℝ)/(n:ℝ))) =
      a₀*Real.exp x*((j:ℝ)/(n:ℝ))^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  rw [Real.exp_add, show (2:ℝ)*Real.log ((j:ℝ)/(n:ℝ)) =
    ((2:ℕ):ℝ)*Real.log ((j:ℝ)/(n:ℝ)) by norm_num,
    Real.exp_nat_mul (Real.log ((j:ℝ)/(n:ℝ))) 2, Real.exp_log (div_pos hj' hn'), mul_assoc]

/-- The zero index contributes zero to the theta derivative series. -/
theorem phiOscillationCoefficient_zero_parameter (k : ℕ) :
    phiOscillationCoefficient k 0 = 0 := by
  have h : phiOscillationIntegrand 0 = 0 := by
    ext w
    simp [phiOscillationIntegrand]
  rw [phiOscillationCoefficient, h, iteratedDeriv_const_zero, zero_div]

/-- The band centers stay in the positive half-line once the
logarithmic lower bound is large enough. -/
theorem phiOscillation_band_center_lower {k n a₀ : ℝ}
    (hk : 0 < k) (hn : 0 < n) (ha₀ : 0 < a₀) (hlog : 0 < Real.log k)
    (hband : n ≤ Real.sqrt k/Real.log k) :
    2*Real.log (Real.log k)+Real.log (a₀/Real.pi) ≤
      Real.log (k*a₀/(Real.pi*n^2)) := by
  have hnk : n*Real.log k ≤ Real.sqrt k := (le_div_iff₀ hlog).mp hband
  have hs := pow_le_pow_left₀ (mul_nonneg hn.le hlog.le) hnk 2
  rw [mul_pow, Real.sq_sqrt hk.le] at hs
  have hratio : (Real.log k)^2 ≤ k/n^2 :=
    (le_div_iff₀ (sq_pos_of_pos hn)).mpr (by simpa only [mul_comm] using hs)
  have hmul := mul_le_mul_of_nonneg_left hratio (show 0 ≤ a₀/Real.pi by positivity)
  have hl := Real.log_le_log (show 0 < (a₀/Real.pi)*(Real.log k)^2 by positivity) hmul
  rw [Real.log_mul (by positivity : a₀/Real.pi ≠ 0) (by positivity : (Real.log k)^2 ≠ 0),
    Real.log_pow] at hl
  have he : (a₀/Real.pi)*(k/n^2) = k*a₀/(Real.pi*n^2) := by ring
  rw [he] at hl
  linarith only [hl]

#print axioms phiOscillation_band_center_lower
#print axioms phiComplexCoordinate_at_band
#print axioms phiOscillation_shifted_parameter_eq
#print axioms phiOscillationCoefficient_zero_parameter

end Nuttall
