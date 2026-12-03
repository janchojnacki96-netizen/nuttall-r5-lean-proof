import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open scoped PowerSeries
open PowerSeries Finsupp

/-- Additivity of the exponential in the two free variables. Written
before substituting into the variables, so later specialization can
use the universal substitution homomorphism. -/
theorem phiFormalExp_free_add :
    (PowerSeries.exp ℝ).subst
      ((MvPowerSeries.X (0:Fin 2) : MvPowerSeries (Fin 2) ℝ) + MvPowerSeries.X 1) =
      (PowerSeries.exp ℝ).subst (MvPowerSeries.X (0:Fin 2) : MvPowerSeries (Fin 2) ℝ) *
        (PowerSeries.exp ℝ).subst (MvPowerSeries.X (1:Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
  ext e
  rw [PowerSeries.coeff_subst_X_zero_add_X_one,PowerSeries.coeff_subst_X_zero_subst_mul_X_one]
  simp only [PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  let i := e 0
  let j := e 1
  change ((i+j).choose i:ℝ)*(1/((i+j).factorial:ℝ)) =
    (1/(i.factorial:ℝ))*(1/(j.factorial:ℝ))
  have hi : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hij : ((i+j).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i+j)
  have H := Nat.choose_mul_factorial_mul_factorial (show i ≤ i+j by omega)
  rw [show i+j-i = j by omega] at H
  have H' : ((i+j).choose i:ℝ)*(i.factorial:ℝ)*(j.factorial:ℝ) = ((i+j).factorial:ℝ) := by
    exact_mod_cast H
  rw [mul_one_div,div_mul_div_comm,one_mul]
  apply (div_eq_div_iff hij (mul_ne_zero hi hj)).2
  simpa only [one_mul,mul_one,mul_assoc] using H'

#print axioms phiFormalExp_free_add

end Nuttall
