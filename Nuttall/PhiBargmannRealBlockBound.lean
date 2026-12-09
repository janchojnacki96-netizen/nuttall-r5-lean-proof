import Nuttall.PhiBargmannFiniteFrobeniusTail
import Nuttall.PhiGeneralTailEnvelope
import Mathlib.Analysis.Matrix.Normed

namespace Nuttall

open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

/-- Real matrix of the factorial-normalized coefficients in the
Gaussian representation of a single square-index term. -/
def phiBargmannRealBlock (p : ℕ) (q X : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j =>
    (bargmannNormalizedCoefficient (-(q-1)*X) (-(q-1)*Real.sqrt X) (-q)
      (i.val,j.val)).re

theorem phiBargmannRealBlock_norm_le {q X : ℝ} (p : ℕ) (hq : 4 ≤ q) (hX : (p:ℝ) ≤ X) :
    ‖phiBargmannRealBlock p q X‖ ≤ 3*Real.exp (-(q/12)*X) := by
  let c (i : Fin p × Fin p) :=
    bargmannNormalizedCoefficient (-(q-1)*X) (-(q-1)*Real.sqrt X) (-q) (i.1.val,i.2.val)
  have hc : ‖phiBargmannRealBlock p q X‖ ≤ Real.sqrt (∑ i, ‖c i‖^2) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    change ‖(c (i,j)).re‖ ^ (2:ℝ) ≤ ‖c (i,j)‖ ^ (2:ℕ)
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact hc.trans ((phiBargmann_finiteFrobenius_le hq
    ((Nat.cast_nonneg p).trans hX) p).trans (phiTail_gaussian_decay hq hX))

#print axioms phiBargmannRealBlock_norm_le

end
end Nuttall
