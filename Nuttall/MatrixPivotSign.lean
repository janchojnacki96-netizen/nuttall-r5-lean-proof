import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- A sign convention agrees with a product of pivots when every
individual pivot agrees. No large product need be evaluated. -/
theorem pointPivotProduct_sign_pos {p : ℕ} (a d : Fin p → ℝ)
    (h : ∀ i, 0 < a i*d i) :
    0 < (∏ i, a i)*(∏ i, d i) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun i _ => h i

/-- If all preceding pivots match and only the final pivot has the
wrong sign, their product has the opposite sign. -/
theorem pointPivotProduct_sign_neg_last {p : ℕ} (a d : Fin (p+1) → ℝ)
    (h : ∀ i : Fin p, 0 < a i.castSucc*d i.castSucc)
    (hlast : a (Fin.last p)*d (Fin.last p) < 0) :
    (∏ i, a i)*(∏ i, d i) < 0 := by
  rw [← Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
  exact mul_neg_of_pos_of_neg (Finset.prod_pos fun i _ => h i) hlast

/-- Transfer a signed pivot product to a value known to have the same
nonzero sign as the product. -/
theorem pointPivotSign_pos {d a w : ℝ} (hdw : 0 < d*w) (had : 0 < a*d) :
    0 < a*w := by
  have hd : d ≠ 0 := by
    intro hd
    rw [hd,zero_mul] at hdw
    exact (lt_irrefl 0) hdw
  apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hd)).mp
  calc
    d^2*(a*w) = (a*d)*(d*w) := by ring
    _ > 0 := mul_pos had hdw

theorem pointPivotSign_neg {d a w : ℝ} (hdw : 0 < d*w) (had : a*d < 0) :
    a*w < 0 := by
  apply neg_pos.mp
  rw [← neg_mul]
  have h : 0 < (-a)*d := by rw [neg_mul]; exact neg_pos.mpr had
  exact pointPivotSign_pos hdw h

#print axioms pointPivotProduct_sign_pos
#print axioms pointPivotProduct_sign_neg_last
#print axioms pointPivotSign_neg

end Nuttall
