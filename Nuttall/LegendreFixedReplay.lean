import Nuttall.LegendreFixedPointStep
import Nuttall.ShiftedLegendreNodeError

namespace Nuttall

open Polynomial
open scoped Polynomial

/-- State and finite range check in one walk, in time linear in the degree. -/
def legendreFixedWalkChecked (Q x : ℤ) : ℕ → (ℤ × ℤ) × Bool
  | 0 => ((Q,x),decide (x.natAbs ≤ (2*Q).natAbs))
  | j+1 =>
    let S := legendreFixedWalkChecked Q x j
    let w := legendreFixedNext Q x S.1.1 S.1.2 j
    ((S.1.2,w),S.2 && decide (w.natAbs ≤ (2*Q).natAbs))

theorem legendreFixedWalkChecked_value (Q x : ℤ) (n : ℕ) :
    (legendreFixedWalkChecked Q x n).1 = legendreFixedWalk Q x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [legendreFixedWalkChecked,legendreFixedWalk,ih]

theorem legendreFixedWalkChecked_bound {Q x : ℤ} (hQ : 0 < Q) {n : ℕ}
    (hc : (legendreFixedWalkChecked Q x n).2 = true) :
    ∀ j ≤ n+1, (legendreFixedValue Q x j).natAbs ≤ (2*Q).natAbs := by
  induction n with
  | zero =>
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · change Q.natAbs ≤ (2*Q).natAbs
      rw [Int.natAbs_mul]
      norm_num
      omega
    · exact of_decide_eq_true hc
  | succ n ih =>
    simp only [legendreFixedWalkChecked,Bool.and_eq_true,decide_eq_true_eq,
      legendreFixedWalkChecked_value] at hc
    intro j hj
    by_cases h : j ≤ n+1
    · exact ih hc.1 j h
    · have hJ : j = n+2 := by omega
      subst j
      rw [legendreFixedValue_step]
      exact hc.2

theorem legendreFixedValue_approx {Q x : ℤ} {z ε : ℝ} (hQ : 0 < Q)
    (hx : |1-2*z| ≤ 1) (hε : 0 ≤ ε) (harg : |(x:ℝ)/(Q:ℝ)-(1-2*z)| ≤ ε)
    (n : ℕ) (hc : (legendreFixedWalkChecked Q x n).2 = true) :
    |(legendreFixedValue Q x n:ℝ)/(Q:ℝ)-aeval z (shiftedLegendre n)| ≤
      (n:ℝ)*ε+(n:ℝ)*((n:ℝ)-1)/2*(3/(Q:ℝ)+4*ε) := by
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  let v (j : ℕ) := (legendreFixedValue Q x j:ℝ)/(Q:ℝ)
  refine abs_shiftedLegendre_node_error_prefix hx hε (by positivity) harg v ?_ rfl n ?_ ?_
  · change (Q:ℝ)/(Q:ℝ) = 1
    exact div_self hQr.ne'
  · intro j hj
    unfold v
    rw [abs_div, abs_of_pos hQr]
    apply (div_le_iff₀ hQr).2
    have H := legendreFixedWalkChecked_bound hQ hc j (by omega)
    have H' : ((legendreFixedValue Q x j).natAbs:ℝ) ≤ ((2*Q:ℤ).natAbs:ℝ) := by
      exact_mod_cast H
    simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_mul,Int.cast_ofNat,
      abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*(Q:ℝ))] using H'
  · intro j _
    unfold v
    rw [legendreFixedValue_step Q x j]
    exact legendreFixedNext_error hQ j

#print axioms legendreFixedValue_approx

end Nuttall
