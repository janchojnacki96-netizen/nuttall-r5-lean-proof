import Nuttall.WitnessNativeThetaTail

namespace Nuttall

open scoped BigOperators

/-- The geometric remainder test used by the native sum guarantees
one fixed-point unit of error for the dimensionless theta series. -/
theorem witness_native_theta_dyadic_cut {X : ℝ} (hX : 3≤X) {n : ℕ} (hn : 1≤n)
    (p : ℕ) (hcut : Real.exp (-X*(n:ℝ)^2) ≤ (2:ℝ)^(-2*(p:ℤ)-40)) :
    |∑' k : ℕ, witnessThetaMassTerm X (n+k)| ≤ (2:ℝ)^(-(p:ℤ)) := by
  let a := Real.exp (-X*(n:ℝ)^2/2)
  let b := (2:ℝ)^(-(p:ℤ)-20)
  have ha : a^2 = Real.exp (-X*(n:ℝ)^2) := by
    dsimp [a]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hb : b^2=(2:ℝ)^(-2*(p:ℤ)-40) := by
    dsimp [b]
    rw [← zpow_natCast,← zpow_mul]
    congr 1 <;> ring
  have hab : a≤b := (sq_le_sq₀ (by dsimp [a]; positivity) (by dsimp [b]; positivity)).mp
    (by rwa [ha,hb])
  refine (witness_native_theta_tail_le hX hn).trans ?_
  calc
    _ ≤ 300*b := mul_le_mul_of_nonneg_left hab (by norm_num)
    _ = (300/(2:ℝ)^(20:ℤ)) * (2:ℝ)^(-(p:ℤ)) := by
      dsimp [b]
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
      ring
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (300:ℝ)/(2:ℝ)^(20:ℤ) ≤ 1 by norm_num) (by positivity : 0 ≤ (2:ℝ)^(-(p:ℤ)))

#print axioms witness_native_theta_dyadic_cut

end Nuttall
