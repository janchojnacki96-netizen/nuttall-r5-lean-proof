import W5.FixedPointIntervalMultiplication
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Nuttall

open W5

/-- Two interval carries reproduce all Gaussian powers with only two
outward multiplications per step. The carries enclose q^((n+1)^2)
and q^(2*n+3), respectively. -/
def witnessThetaPowerState (D : ℤ) (q : FixedIntInterval) : ℕ →
    FixedIntInterval × FixedIntInterval
  | 0 => (q,(q.mul D q).mul D q)
  | n+1 =>
      let (v, step) := witnessThetaPowerState D q n
      (v.mul D step,step.mul D (q.mul D q))

theorem witnessThetaPowerState_containsReal (D : ℤ) (hD : 0 < D)
    {q : FixedIntInterval} {z : ℝ} (hz : (q.asQInterval D).ContainsReal z)
    (n : ℕ) :
    (((witnessThetaPowerState D q n).1).asQInterval D).ContainsReal (z^(n+1)^2) ∧
      (((witnessThetaPowerState D q n).2).asQInterval D).ContainsReal (z^(2*n+3)) := by
  have hs : ((q.mul D q).asQInterval D).ContainsReal (z^2) := by
    simpa only [pow_two] using FixedIntInterval.mul_containsReal D hD q q z z hz hz
  induction n with
  | zero =>
    constructor
    · simpa only [witnessThetaPowerState,Nat.zero_add,one_pow,pow_one] using hz
    · simpa only [witnessThetaPowerState,mul_zero,zero_add,pow_succ _ 2] using
        FixedIntInterval.mul_containsReal D hD (q.mul D q) q (z^2) z hs hz
  | succ n ih =>
    obtain ⟨hv,ht⟩ := ih
    constructor
    · change (((witnessThetaPowerState D q n).1.mul D
          (witnessThetaPowerState D q n).2).asQInterval D).ContainsReal _
      have H := FixedIntInterval.mul_containsReal D hD _ _ _ _ hv ht
      rw [← pow_add] at H
      have he : (n+1)^2+(2*n+3) = (n+1+1)^2 := by ring
      rw [he] at H
      exact H
    · change (((witnessThetaPowerState D q n).2.mul D (q.mul D q)).asQInterval D).ContainsReal _
      have H := FixedIntInterval.mul_containsReal D hD _ _ _ _ ht hs
      rw [← pow_add] at H
      have he : (2*n+3)+2 = 2*(n+1)+3 := by omega
      rw [he] at H
      exact H

theorem witnessThetaPowerState_contains_gaussian (D : ℤ) (hD : 0 < D)
    {q : FixedIntInterval} {X : ℝ} (h : (q.asQInterval D).ContainsReal (Real.exp (-X)))
    (n : ℕ) :
    (((witnessThetaPowerState D q n).1).asQInterval D).ContainsReal
      (Real.exp (-X*((n+1:ℕ):ℝ)^2)) := by
  have H := (witnessThetaPowerState_containsReal D hD h n).1
  rw [← Real.exp_nat_mul] at H
  push_cast at H
  simpa only [mul_comm,Nat.cast_add,Nat.cast_one] using H

#print axioms witnessThetaPowerState_contains_gaussian

end Nuttall
