import Nuttall.PointWitnessArithmeticData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.Positivity

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators

private theorem abs_pivot_pos_of_check (d : PointWitnessArithmeticData) {q : ℕ}
    (h : d.check q = true) (i : Fin d.dimension) : 0 < |d.pivot i| := by
  have H := ((d.bounds_of_check h).2 i).2.2.1
  have H₀ : 0 ≤ (d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) := by positivity
  exact H₀.trans_lt H

theorem signed_pivot_pos_before_bad (d : PointWitnessArithmeticData) {q : ℕ}
    (h : d.check q = true) (i : Fin d.dimension) (hi : i.val+1≠q) :
    0 < (-1:ℝ)^i.val*(d.pivot i:ℝ) := by
  have hs := ((d.bounds_of_check h).2 i).2.2.2
  have hn : d.pivot i ≠ 0 := abs_ne_zero.mp (ne_of_gt (abs_pivot_pos_of_check d h i))
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases he : i.val%2=0
  · rw [he, pow_zero,one_mul]
    exact_mod_cast hs.mpr ⟨fun _ => hi, fun _ => he⟩
  · have ho : i.val%2=1 := by omega
    rw [ho,pow_one,neg_one_mul,neg_pos]
    have hn' : ¬ 0 < d.pivot i := fun H => he ((hs.mp H).2 hi)
    exact_mod_cast lt_of_le_of_ne (le_of_not_gt hn') hn

theorem signed_pivot_neg_at_bad (d : PointWitnessArithmeticData) {q : ℕ}
    (h : d.check q = true) (i : Fin d.dimension) (hi : i.val+1=q) :
    (-1:ℝ)^i.val*(d.pivot i:ℝ) < 0 := by
  have hs := ((d.bounds_of_check h).2 i).2.2.2
  have hn : d.pivot i ≠ 0 := abs_ne_zero.mp (ne_of_gt (abs_pivot_pos_of_check d h i))
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases he : i.val%2=0
  · rw [he,pow_zero,one_mul]
    have hn' : ¬ 0 < d.pivot i := fun H => (hs.mp H).1 he hi
    exact_mod_cast lt_of_le_of_ne (le_of_not_gt hn') hn
  · have ho : i.val%2=1 := by omega
    rw [ho,pow_one,neg_one_mul,neg_lt_zero]
    exact_mod_cast hs.mpr ⟨fun H => (he H).elim, fun H => (H hi).elim⟩

private theorem signed_product_identity {p : ℕ} (a : Fin p → ℝ) :
    (∏ i : Fin p, (-1:ℝ)^i.val*a i) =
      (-1:ℝ)^(p*(p-1)/2) * ∏ i : Fin p, a i := by
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]

/-- Every checked strict prefix has the alternating determinant sign. -/
theorem signed_leading_pivot_product_pos (d : PointWitnessArithmeticData) {q p : ℕ}
    (h : d.check q = true) (hp : p < q) (hl : p ≤ d.dimension) :
    0 < (-1:ℝ)^(p*(p-1)/2) * ∏ i : Fin p, (d.pivot (Fin.castLE hl i):ℝ) := by
  rw [← signed_product_identity]
  exact Finset.prod_pos fun i _ =>
    signed_pivot_pos_before_bad d h (Fin.castLE hl i) (by change i.val+1≠q; have := i.isLt; omega)

/-- At the specified first incorrect order exactly its last pivot sign
is reversed, so the signed product of the leading pivots is negative. -/
theorem signed_leading_pivot_product_neg (d : PointWitnessArithmeticData) {k : ℕ}
    (h : d.check (k+1) = true) (hl : k+1 ≤ d.dimension) :
    (-1:ℝ)^((k+1)*((k+1)-1)/2) *
      (∏ i : Fin (k+1), (d.pivot (Fin.castLE hl i):ℝ)) < 0 := by
  rw [← signed_product_identity, Fin.prod_univ_castSucc]
  refine mul_neg_of_pos_of_neg (Finset.prod_pos fun i _ => ?_) ?_
  · exact signed_pivot_pos_before_bad d h (Fin.castLE hl i.castSucc) (by change i.val+1≠k+1; have := i.isLt; omega)
  · exact signed_pivot_neg_at_bad d h (Fin.castLE hl (Fin.last k)) rfl

#print axioms signed_leading_pivot_product_pos
#print axioms signed_leading_pivot_product_neg

end Nuttall.PointWitnessArithmeticData
