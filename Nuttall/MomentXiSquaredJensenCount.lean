import Nuttall.MomentXiSquaredJensen

namespace Nuttall

open Complex Metric

private theorem xi_growth_argument_le_eight_pow (n : ℕ) :
    let a := 2*Real.sqrt (2*(16:ℝ)^n)+1
    a*Real.sqrt a ≤ 15*(8:ℝ)^n := by
  dsimp only
  have h₄ : (1:ℝ)≤4^n := one_le_pow₀ (by norm_num)
  have h₈ : (1:ℝ)≤8^n := one_le_pow₀ (by norm_num)
  have h₁ : Real.sqrt (2*(16:ℝ)^n) ≤ 2*(4:ℝ)^n := by
    calc
      _ ≤ Real.sqrt ((2*(4:ℝ)^n)^2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow,pow_right_comm (4:ℝ) n 2,show (4:ℝ)^2=16 by norm_num]
        have := pow_nonneg (by norm_num : (0:ℝ)≤16) n
        nlinarith
      _ = _ := Real.sqrt_sq (by positivity)
  have h₂ : 2*Real.sqrt (2*(16:ℝ)^n)+1 ≤ 5*(4:ℝ)^n := by linarith only [h₁,h₄]
  have h₃ : Real.sqrt (2*Real.sqrt (2*(16:ℝ)^n)+1) ≤ 3*(2:ℝ)^n := by
    calc
      _ ≤ Real.sqrt ((3*(2:ℝ)^n)^2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow,pow_right_comm (2:ℝ) n 2,show (2:ℝ)^2=4 by norm_num]
        nlinarith only [h₂,h₄]
      _ = _ := Real.sqrt_sq (by positivity)
  calc
    _ ≤ (5*(4:ℝ)^n)*(3*(2:ℝ)^n) := mul_le_mul h₂ h₃ (by positivity) (by positivity)
    _ = _ := by
      rw [show (5*(4:ℝ)^n)*(3*(2:ℝ)^n) = 15*((4:ℝ)^n*(2:ℝ)^n) by ring,← mul_pow]
      norm_num

/-- On radii 16^n Jensen yields a zero count bounded by C·8^n.
No external zero-density estimate is used in this implication. -/
theorem xiIntegralSquaredSeries_geometric_zero_count :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      ((∑ᶠ u, MeromorphicOn.divisor xiIntegralSquaredSeries.sum
        (closedBall 0 ((16:ℝ)^n)) u : ℤ):ℝ) ≤ C*8^n := by
  let M := ‖xiIntegralSquaredSeries.sum 0‖
  let L := Real.log (256/M)
  have hM : 0<M := norm_pos_iff.mpr xiIntegralSquaredSeries_at_zero_ne_zero
  have hL₂ : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(|L| + 15)/Real.log 2,div_nonneg (by positivity) hL₂.le,?_⟩
  intro n
  let W := (2*Real.sqrt (2*(16:ℝ)^n)+1)*Real.sqrt (2*Real.sqrt (2*(16:ℝ)^n)+1)
  have H := xiIntegralSquaredSeries_jensen (r:=(16:ℝ)^n) (by positivity)
  have hB : Real.log (xiSquaredRadialMajorant (2*(16:ℝ)^n) / M) = L+W := by
    change Real.log (256*Real.exp W / M) = _
    rw [show 256*Real.exp W / M = (256/M)*Real.exp W by ring,
      Real.log_mul (div_ne_zero (by norm_num) hM.ne') (Real.exp_ne_zero W),Real.log_exp]
  change _ ≤ Real.log (xiSquaredRadialMajorant (2*(16:ℝ)^n) / M) / Real.log 2 at H
  rw [hB] at H
  have h₈ : (1:ℝ)≤8^n := one_le_pow₀ (by norm_num)
  have h₀ : |L|≤|L| * (8:ℝ)^n := le_mul_of_one_le_right (abs_nonneg _) h₈
  have h₁ : W ≤ 15*(8:ℝ)^n := xi_growth_argument_le_eight_pow n
  refine H.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [le_abs_self L,h₀,h₁]) hL₂.le

/-- The same geometric scale controls the logarithmic growth of
normalized xi on the larger disks used to choose separated circles. -/
theorem xiNormalizedSquare_geometric_growth :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, ∀ z : ℂ, ‖z‖≤2*(16:ℝ)^n →
      ‖xiNormalizedSquare z‖≤Real.exp (C*8^n) := by
  let c : ℂ := ((riemannXiEvenCoefficient 0:ℝ):ℂ)⁻¹
  let d : ℝ := ‖c‖*256
  let C := |Real.log d| + 15
  have hc : c≠0 := by
    apply inv_ne_zero
    rw [← xiIntegralSquaredSeries_sum_zero]
    exact xiIntegralSquaredSeries_at_zero_ne_zero
  have hd : 0<d := by dsimp [d]; exact mul_pos (norm_pos_iff.mpr hc) (by norm_num)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n z hz
  let a := 2*Real.sqrt ‖z‖+1
  let b := 2*Real.sqrt (2*(16:ℝ)^n)+1
  have hna : 0≤a := by dsimp [a]; positivity
  have hnb : 0≤b := by dsimp [b]; positivity
  have hab : a≤b := by dsimp [a,b]; gcongr
  have haB : a*Real.sqrt a≤15*(8:ℝ)^n :=
    (mul_le_mul hab (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg _) hnb).trans
      (xi_growth_argument_le_eight_pow n)
  have hD : 1≤(8:ℝ)^n := one_le_pow₀ (by norm_num)
  have hL : Real.log d≤|Real.log d| * (8:ℝ)^n :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hD)
  unfold xiNormalizedSquare
  rw [norm_mul]
  change ‖c‖*‖xiIntegralSquaredSeries.sum z‖≤_
  calc
    _ ≤ ‖c‖*(256*Real.exp (a*Real.sqrt a)) :=
      mul_le_mul_of_nonneg_left (norm_xiIntegralSquaredSeries_le_stretched_exp z) (norm_nonneg _)
    _ = Real.exp (Real.log d+a*Real.sqrt a) := by
      rw [Real.exp_add,Real.exp_log hd]; dsimp [d]; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [C]; nlinarith only [hL,haB])

#print axioms xiNormalizedSquare_geometric_growth
#print axioms xiIntegralSquaredSeries_geometric_zero_count

end Nuttall
