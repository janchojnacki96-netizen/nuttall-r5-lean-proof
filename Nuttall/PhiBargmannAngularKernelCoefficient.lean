import Nuttall.PhiBargmannAngularProductCoefficient
import Nuttall.PhiBargmannAngularKernel
import Nuttall.PhiBargmannMonomialRadius

namespace Nuttall

open scoped BigOperators

noncomputable section

variable {T : ℝ} [Fact (0 < T)]

/-- The selected torus coefficient has exactly the expected radial powers. -/
theorem bargmannAngular_kernel_coefficient_radius
    (A B D C r s : ℂ) (i j : ℕ) :
    bargmannAngularCoefficient (T:=T) ((i:ℤ),(j:ℤ))
      (bargmannAngularKernel A (B*r) (D*s) (C*r*s)) =
      Complex.exp A * (r^i*s^j *
        ∑ k ∈ Finset.range (min i j+1), bargmannTripleScalar B D C (i-k,j-k,k)) := by
  rw [bargmannAngularKernel,map_smul,bargmannAngular_product_exponential_coefficient]
  rw [smul_eq_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have H := Finset.mem_range.mp hk
  have E := bargmann_selected_monomial_radius B D C r s (i:=i) (j:=j) (k:=k)
    (by omega) (by omega)
  simp only [bargmannTripleScalar]
  calc
    _ = (((((i-k).factorial:ℂ)⁻¹)*(((j-k).factorial:ℂ)⁻¹))*((k.factorial:ℂ)⁻¹)) *
      ((B*r)^(i-k)*(D*s)^(j-k)*(C*r*s)^k) := by ring
    _ = _ := by rw [E]; ring

#print axioms bargmannAngular_kernel_coefficient_radius

end
end Nuttall
