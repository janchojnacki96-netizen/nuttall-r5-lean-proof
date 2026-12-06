import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace Nuttall

open scoped BigOperators

/-- State at layer i: numerator of x^i, numerator of the geometric
sum with denominator b^i, and numerator of the finite score with
denominator (b^i Q)^2. No rational arithmetic occurs in the recurrence. -/
private def parityNatAcc (a b : ℕ) (F : ℕ → ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | i+1 =>
      let s := parityNatAcc a b F i
      (s.1*a,b*(s.2.1+s.1),
        b^2*(s.2.2+s.1*(2*s.2.1+s.1)*(F i)^2))

private theorem parityNatAcc_normalized_eq (a b Q : ℕ) (F : ℕ → ℕ)
    (hb : b ≠ 0) (hQ : Q ≠ 0) (m : ℕ) :
    let s := parityNatAcc a b F m
    let x := (a:ℚ)/b
    let y := (b:ℚ)^m
    (s.1:ℚ)/y = x^m ∧
    (s.2.1:ℚ)/y = (∑ j ∈ Finset.range m,x^j) ∧
    (s.2.2:ℚ)/(y*Q)^2 =
      ∑ i ∈ Finset.range m,x^i*(2*(∑ j ∈ Finset.range i,x^j)+x^i)*((F i:ℚ)/Q)^2 := by
  let x := (a:ℚ)/b
  have hb' : (b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hQ' : (Q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  induction m with
  | zero => simp [parityNatAcc]
  | succ m ih =>
    let s := parityNatAcc a b F m
    let y := (b:ℚ)^m
    change (s.1:ℚ)/y = x^m ∧
      (s.2.1:ℚ)/y = (∑ j ∈ Finset.range m,x^j) ∧
      (s.2.2:ℚ)/(y*Q)^2 =
        ∑ i ∈ Finset.range m,x^i*(2*(∑ j ∈ Finset.range i,x^j)+x^i)*((F i:ℚ)/Q)^2 at ih
    obtain ⟨hp,hg,hs⟩ := ih
    have hy : y ≠ 0 := pow_ne_zero m hb'
    change ((s.1*a:ℕ):ℚ)/(b:ℚ)^(m+1) = x^(m+1) ∧
      ((b*(s.2.1+s.1):ℕ):ℚ)/(b:ℚ)^(m+1) = (∑ j ∈ Finset.range (m+1),x^j) ∧
      ((b^2*(s.2.2+s.1*(2*s.2.1+s.1)*(F m)^2):ℕ):ℚ)/(((b:ℚ)^(m+1))*Q)^2 =
        ∑ i ∈ Finset.range (m+1),x^i*(2*(∑ j ∈ Finset.range i,x^j)+x^i)*((F i:ℚ)/Q)^2
    refine ⟨?_,?_,?_⟩
    · calc
        _ = ((s.1:ℚ)/y)*x := by
          push_cast
          rw [pow_succ (b:ℚ) m]
          change (s.1:ℚ)*a/(y*b) = ((s.1:ℚ)/y)*((a:ℚ)/b)
          exact div_mul_div_comm _ _ _ _ |>.symm
        _ = _ := by rw [hp,pow_succ]
    · calc
        _ = (s.2.1:ℚ)/y+(s.1:ℚ)/y := by
          push_cast
          rw [pow_succ (b:ℚ) m]
          change (b:ℚ)*((s.2.1:ℚ)+s.1)/(y*b) = _
          field_simp [hy,hb']
        _ = _ := by rw [hg,hp,Finset.sum_range_succ]
    · calc
        _ = (s.2.2:ℚ)/(y*Q)^2+
            ((s.1:ℚ)/y)*(2*((s.2.1:ℚ)/y)+((s.1:ℚ)/y))*((F m:ℚ)/Q)^2 := by
          push_cast
          rw [pow_succ (b:ℚ) m]
          change (b:ℚ)^2*((s.2.2:ℚ)+s.1*(2*(s.2.1:ℚ)+s.1)*(F m:ℚ)^2)/
            ((y*b)*Q)^2 = _
          field_simp [hy,hb',hQ']
        _ = _ := by rw [hs,hp,hg,Finset.sum_range_succ]

/-- Exact rational score with integer accumulation and one final division. -/
def parityLayerIntegerScore (a b Q m : ℕ) (F : ℕ → ℕ) : ℚ :=
  let Z := (parityNatAcc a b F m).2.2
  ((Z*(b-a)^2+2*a^m*b^(m+2)*Q^2:ℕ):ℚ) /
    ((b:ℚ)^(2*m)*(Q:ℚ)^2*((b-a:ℕ):ℚ)^2)

theorem parityLayerIntegerScore_eq (a b Q m : ℕ) (F : ℕ → ℕ)
    (hab : a < b) (hQ : Q ≠ 0) :
    parityLayerIntegerScore a b Q m F =
      (∑ i ∈ Finset.range m, ((a:ℚ)/b)^i *
        (2*(∑ j ∈ Finset.range i,((a:ℚ)/b)^j)+((a:ℚ)/b)^i)*((F i:ℚ)/Q)^2) +
      2*((a:ℚ)/b)^m/(1-(a:ℚ)/b)^2 := by
  have hb0 : b ≠ 0 := by omega
  have hb : (b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hQ' : (Q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
  have hd : (b:ℚ)-(a:ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hab))
  have hs := (parityNatAcc_normalized_eq a b Q F hb0 hQ m).2.2
  rw [← hs]
  dsimp only [parityLayerIntegerScore]
  push_cast [Nat.cast_sub hab.le]
  rw [show (1:ℚ)-(a:ℚ)/b = ((b:ℚ)-(a:ℚ))/b by field_simp [hb],
    Nat.mul_comm 2 m,pow_mul,show m+2 = m+1+1 by omega,pow_succ (b:ℚ) (m+1),pow_succ (b:ℚ) m,
    div_pow]
  field_simp [hb,hQ',hd]

#print axioms parityLayerIntegerScore_eq

end Nuttall
