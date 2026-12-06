import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Nuttall

/-- Two consecutive integer weights surround the true reciprocal root. -/
def schurFineWeight (Q n : ℕ) : ℕ := Nat.sqrt (Q^2/n)

theorem schurFineWeight_bounds {Q n : ℕ} (hQ : 0 < Q) (hn : 0 < n) :
    (schurFineWeight Q n:ℝ)/Q ≤ (Real.sqrt (n:ℝ))⁻¹ ∧
      (Real.sqrt (n:ℝ))⁻¹ ≤ ((schurFineWeight Q n:ℝ)+1)/Q := by
  let a := schurFineWeight Q n
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hQ' : 0 < (Q:ℝ) := Nat.cast_pos.mpr hQ
  have hS : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn'
  have ha : a^2*n ≤ Q^2 := (Nat.le_div_iff_mul_le hn).mp (Nat.sqrt_le' _)
  have hA : Q^2 < (a+1)^2*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_sqrt' _)
  have hL : (a:ℝ)^2*(n:ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast ha
  have hU : (Q:ℝ)^2 ≤ ((a:ℝ)+1)^2*(n:ℝ) := by exact_mod_cast hA.le
  have hL' : (a:ℝ)*Real.sqrt (n:ℝ) ≤ (Q:ℝ) := by
    apply (sq_le_sq₀ (by positivity) hQ'.le).mp
    rwa [mul_pow,Real.sq_sqrt hn'.le]
  have hU' : (Q:ℝ) ≤ ((a:ℝ)+1)*Real.sqrt (n:ℝ) := by
    apply (sq_le_sq₀ hQ'.le (by positivity)).mp
    rwa [mul_pow,Real.sq_sqrt hn'.le]
  change ((a:ℝ)/Q ≤ (Real.sqrt (n:ℝ))⁻¹) ∧ ((Real.sqrt (n:ℝ))⁻¹ ≤ ((a:ℝ)+1)/Q)
  rw [← one_div (Real.sqrt (n:ℝ))]
  exact ⟨(div_le_div_iff₀ hQ' hS).2 (by simpa using hL'),
    (div_le_div_iff₀ hS hQ').2 (by simpa using hU')⟩

#print axioms schurFineWeight_bounds

end Nuttall
