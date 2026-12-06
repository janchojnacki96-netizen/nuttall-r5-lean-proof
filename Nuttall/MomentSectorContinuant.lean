import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall

/-- The normalized continuant for the centered quadratic Toeplitz
factor. The determinant recurrence is established separately. -/
noncomputable def sectorContinuant (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*Real.cos θ
  | n+2 => 2*Real.cos θ*sectorContinuant θ (n+1)-sectorContinuant θ n

theorem sectorContinuant_eq_chebyshev (θ : ℝ) (n : ℕ) :
    sectorContinuant θ n =
      (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sectorContinuant]
  | one => norm_num [sectorContinuant, Polynomial.Chebyshev.U_one]
  | more n h₀ h₁ =>
    rw [sectorContinuant, h₀, h₁]
    push_cast
    rw [Polynomial.Chebyshev.U_add_two]
    simp

theorem sectorContinuant_zero_angle (n : ℕ) :
    sectorContinuant 0 n = (n:ℝ)+1 := by
  rw [sectorContinuant_eq_chebyshev, Real.cos_zero, Polynomial.Chebyshev.U_eval_one]
  push_cast <;> rfl

/-- The formula without division works even at the boundary angle
where sine vanishes. -/
theorem sectorContinuant_mul_sin (θ : ℝ) (n : ℕ) :
    sectorContinuant θ n*Real.sin θ = Real.sin (((n:ℝ)+1)*θ) := by
  rw [sectorContinuant_eq_chebyshev, Polynomial.Chebyshev.U_real_cos]
  push_cast <;> rfl

theorem sectorContinuant_pos {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ)
    (h : ((n:ℝ)+1)*θ < Real.pi) :
    0 < sectorContinuant θ n := by
  rcases hθ.eq_or_lt with he|hp
  · rw [← he,sectorContinuant_zero_angle]
    positivity
  · have H : 0 < ((n:ℝ)+1)*θ := by positivity
    have hθπ : θ<Real.pi := lt_of_le_of_lt (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp.le]) h
    have hsin := Real.sin_pos_of_pos_of_lt_pi hp hθπ
    have hn := Real.sin_pos_of_pos_of_lt_pi H h
    have he := sectorContinuant_mul_sin θ n
    exact (mul_pos_iff_of_pos_right hsin).mp (by simpa only [he] using hn)

#print axioms sectorContinuant_pos

end Nuttall
