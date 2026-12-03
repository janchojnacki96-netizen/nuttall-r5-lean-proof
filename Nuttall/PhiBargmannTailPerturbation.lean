import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped Matrix.Norms.Frobenius
open Matrix

/-- Scalar-to-matrix reduction for the general-rank perturbation.
The Frobenius sandwich assumption is separate from the Gaussian
bound on G and does not use any dimension-dependent norm conversion. -/
theorem phiBargmann_tailTerm_frobenius_le {p : ℕ} (P G : Matrix (Fin p) (Fin p) ℝ)
    {q X : ℝ} (hq : 4 ≤ q) (hX : 1 ≤ X)
    (hPGP : ‖P*G*P.transpose‖ ≤ 4*‖G‖)
    (hG : ‖G‖ ≤ 3*Real.exp (-(q/12)*X)) :
    ‖q • ((2*q*X) • (P*G*P.transpose) - (3:ℝ) • G)‖ ≤
      27*X*q^2*Real.exp (-(q/12)*X) := by
  have hq₀ : 0 ≤ q := by linarith
  have hX₀ : 0 ≤ X := by linarith
  have hscale : 0 ≤ 2*q*X := by positivity
  have hqX : 3 ≤ q*X := by
    have H := mul_le_mul_of_nonneg_left hX hq₀
    linarith
  calc
    _ ≤ q*((2*q*X)*‖P*G*P.transpose‖+3*‖G‖) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq₀]
      apply mul_le_mul_of_nonneg_left _ hq₀
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hscale,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    _ ≤ q*((2*q*X)*(4*‖G‖)+3*‖G‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hPGP hscale) le_rfl) hq₀
    _ = q*((8*q*X+3)*‖G‖) := by ring
    _ ≤ q*((9*q*X)*‖G‖) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith only [hqX]) (norm_nonneg _)) hq₀
    _ ≤ q*((9*q*X)*(3*Real.exp (-(q/12)*X))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity)) hq₀
    _ = _ := by ring

#print axioms phiBargmann_tailTerm_frobenius_le

end Nuttall
