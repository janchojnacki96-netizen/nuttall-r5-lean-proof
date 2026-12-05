import Nuttall.UpperToeplitzConvolution

namespace Nuttall

open scoped BigOperators

/-- Coefficients of a finite prefix of normalized triangular Toeplitz
factors, with the multiplication order fixed by the factor list. -/
def sectorToeplitzPrefixCoefficients {R : Type*} [Semiring R] (a : ℕ → ℕ → R) :
    ℕ → ℕ → R
  | 0 => fun j => if j = 0 then 1 else 0
  | n+1 => upperToeplitzConvolution (sectorToeplitzPrefixCoefficients a n) (a n)

theorem upperToeplitz_delta_eq_one {R : Type*} [Semiring R] (m : ℕ) :
    upperToeplitz m (fun j => if j = 0 then 1 else 0 : ℕ → R) = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [upperToeplitz,Matrix.one_apply]
  by_cases h' : i ≤ j
  · have hval : i.val ≠ j.val := fun E => h (Fin.val_injective E)
    have hlt : i.val < j.val := lt_of_le_of_ne (show i.val ≤ j.val from h') hval
    have H : j.val - i.val ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
    simp [upperToeplitz,Matrix.one_apply,h,h',H]
  · simp [upperToeplitz,Matrix.one_apply,h,h']

/-- The coefficient convolution and the actual matrix product agree
for every size and every finite prefix. -/
theorem upperToeplitz_prefixCoefficients_eq_product {R : Type*} [Semiring R]
    (m : ℕ) (a : ℕ → ℕ → R) (n : ℕ) :
    upperToeplitz m (sectorToeplitzPrefixCoefficients a n) =
      ((List.range n).map (fun k => upperToeplitz m (a k))).prod := by
  induction n with
  | zero =>
    simpa only [sectorToeplitzPrefixCoefficients,List.range_zero,List.map_nil,List.prod_nil]
      using upperToeplitz_delta_eq_one (R:=R) m
  | succ n ih =>
    rw [sectorToeplitzPrefixCoefficients,← upperToeplitz_mul,ih,List.range_succ,List.map_append,List.prod_append]
    simp

#print axioms upperToeplitz_prefixCoefficients_eq_product

end Nuttall
