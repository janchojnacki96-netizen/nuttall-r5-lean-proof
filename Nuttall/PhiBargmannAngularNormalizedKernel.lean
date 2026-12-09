import Nuttall.PhiBargmannAngularKernelCoefficient
import Nuttall.PhiBargmannTripleNormalization

namespace Nuttall

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- The selected kernel coefficient is the normalized manuscript polynomial. -/
theorem bargmannAngular_kernel_coefficient_normalized
    (A B C r s : ℂ) (i j : ℕ) :
    bargmannAngularCoefficient (T:=T) ((i:ℤ),(j:ℤ))
      (bargmannAngularKernel A (B*r) (B*s) (C*r*s)) =
      (r^i*s^j) * (Complex.exp A*bargmannSymmetricCoefficient B C i j /
        ((i.factorial:ℂ)*(j.factorial:ℂ))) := by
  rw [bargmannAngular_kernel_coefficient_radius, ← bargmannTripleScalar_sum_eq_symmetric]
  have hi : (i.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  field_simp [hi,hj] <;> ring

#print axioms bargmannAngular_kernel_coefficient_normalized

end
end Nuttall
