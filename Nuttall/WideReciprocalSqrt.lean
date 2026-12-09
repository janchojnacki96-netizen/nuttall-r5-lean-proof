import Nuttall.FiniteScalarScore
import Mathlib.Data.Nat.Sqrt

namespace Nuttall

/-- An exact floor for the reciprocal square root at an arbitrary integer scale. -/
def wideReciprocalSqrtFloor (D n : ℕ) : ℕ := Nat.sqrt (D^2/n)

/-- The floor and its successor bound the reciprocal square root.
Using a wide scale before multiplication avoids the normalization blow-up
from premature fixed-point rounding in high small-rank entries. -/
theorem wideReciprocalSqrtFloor_sound {D n : ℕ} (hD : 0 < D) (hn : 0 < n) :
    (wideReciprocalSqrtFloor D n : ℝ)/D ≤ 1/Real.sqrt (n:ℝ) ∧
      1/Real.sqrt (n:ℝ) ≤ ((wideReciprocalSqrtFloor D n + 1 : ℕ):ℝ)/D := by
  let a := wideReciprocalSqrtFloor D n
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hsq : a^2*n ≤ D^2 := (Nat.le_div_iff_mul_le hn).1 (Nat.sqrt_le' _)
  have hu : D^2 ≤ n*(a+1)^2 := by
    have H := ((Nat.div_lt_iff_lt_mul hn).1 (Nat.lt_succ_sqrt' (D^2/n))).le
    simpa only [a,wideReciprocalSqrtFloor,Nat.succ_eq_add_one,mul_comm] using H
  refine ⟨?_,scalarWeight_sound hD hn hu⟩
  apply (div_le_div_iff₀ hD' (Real.sqrt_pos.2 hn')).2
  rw [one_mul]
  apply (sq_le_sq₀ (by positivity) hD'.le).1
  rw [mul_pow, Real.sq_sqrt hn'.le]
  exact_mod_cast hsq

#print axioms wideReciprocalSqrtFloor_sound

end Nuttall
