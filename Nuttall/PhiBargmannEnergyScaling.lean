import Nuttall.PhiBargmannEnergyNormalization
import Nuttall.PhiBargmannSymmetricScaling

namespace Nuttall

open scoped BigOperators

/-- The nonnegative radius weights in the finite Frobenius sum are
the exact squared effect of applying the same scaling to both variables. -/
theorem bargmannNormalizedCoefficient_scale_norm_sq
    (A B C : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : ℕ × ℕ) :
    ‖bargmannNormalizedCoefficient A (B*Real.sqrt ρ) (C*ρ) i‖^2 =
      ‖bargmannNormalizedCoefficient A B C i‖^2 * ρ^(i.1+i.2) := by
  let t := Real.sqrt ρ
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t^2 = ρ := Real.sq_sqrt hρ
  have hc : ((t:ℂ)^2) = (ρ:ℂ) := by exact_mod_cast hs
  have H : bargmannNormalizedCoefficient A (B*t) (C*ρ) i =
      (t:ℂ)^(i.1+i.2)*bargmannNormalizedCoefficient A B C i := by
    simp only [bargmannNormalizedCoefficient,Complex.ofReal_mul,← hc,
      bargmannSymmetricCoefficient_scale]
    calc
      _ = ((t:ℂ)^(i.1+i.2) * (Complex.exp (A:ℂ) *
        bargmannSymmetricCoefficient (B:ℂ) (C:ℂ) i.1 i.2)) /
        (Real.sqrt ((i.1.factorial:ℝ)*(i.2.factorial:ℝ)):ℂ) := by ring
      _ = _ := by rw [mul_div_assoc]
  change ‖bargmannNormalizedCoefficient A (B*t) (C*ρ) i‖^2 = _
  rw [H,norm_mul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    ← pow_mul,Nat.mul_comm (i.1+i.2) 2,pow_mul,hs,mul_comm]

#print axioms bargmannNormalizedCoefficient_scale_norm_sq

end Nuttall
