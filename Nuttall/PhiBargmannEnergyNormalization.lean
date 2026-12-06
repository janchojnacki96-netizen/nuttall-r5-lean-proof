import Nuttall.PhiBargmannPolarEnergyCompare
import Mathlib.Tactic.FieldSimp

namespace Nuttall

open scoped ENNReal BigOperators

noncomputable section

def bargmannNormalizedCoefficient (A B C : ℝ) (i : ℕ × ℕ) : ℂ :=
  Complex.exp (A:ℂ)*bargmannSymmetricCoefficient (B:ℂ) (C:ℂ) i.1 i.2 /
    (Real.sqrt ((i.1.factorial:ℝ)*(i.2.factorial:ℝ)):ℂ)

/-- Multiplication by the two Gaussian radial factorials changes
ordinary Taylor energy into factorial-normalized energy. -/
theorem bargmann_energy_normalization (A B C : ℝ) (i : ℕ × ℕ) :
    (ENNReal.ofReal (Real.pi^2*‖bargmannUnitCoefficient A B C i‖^2) *
      (i.1.factorial:ℝ≥0∞)) * (i.2.factorial:ℝ≥0∞) =
    ENNReal.ofReal (Real.pi^2*‖bargmannNormalizedCoefficient A B C i‖^2) := by
  let v : ℂ := Complex.exp (A:ℂ)*bargmannSymmetricCoefficient (B:ℂ) (C:ℂ) i.1 i.2
  let d : ℝ := (i.1.factorial:ℝ)*(i.2.factorial:ℝ)
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos i.1) (by exact_mod_cast Nat.factorial_pos i.2)
  have hc : ((i.1.factorial:ℂ)*(i.2.factorial:ℂ)) = (d:ℂ) := by simp [d,Complex.ofReal_mul]
  have hi : ENNReal.ofReal (i.1.factorial:ℝ) = (i.1.factorial:ℝ≥0∞) := by simp
  have hj : ENNReal.ofReal (i.2.factorial:ℝ) = (i.2.factorial:ℝ≥0∞) := by simp
  have hd' : ENNReal.ofReal d = (i.1.factorial:ℝ≥0∞)*(i.2.factorial:ℝ≥0∞) := by
    change ENNReal.ofReal ((i.1.factorial:ℝ)*(i.2.factorial:ℝ)) = _
    rw [ENNReal.ofReal_mul (by positivity),hi,hj]
  rw [bargmannUnitCoefficient,bargmannNormalizedCoefficient,hc,mul_assoc,← hd',
    ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal ((Real.pi^2*‖v/(d:ℂ)‖^2)*d) =
    ENNReal.ofReal (Real.pi^2*‖v/(Real.sqrt d:ℂ)‖^2)
  congr 1
  simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
    abs_of_nonneg (Real.sqrt_nonneg d),div_pow,Real.sq_sqrt hd.le]
  field_simp [hd.ne'] <;> ring

#print axioms bargmann_energy_normalization

end
end Nuttall
