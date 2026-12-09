import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.DivMod
import Mathlib.Tactic

namespace Nuttall

open scoped BigOperators

/-- Least significant coefficient first. Signed coefficients are allowed. -/
def signedRadixPack (b : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + b*signedRadixPack b n (fun i => f (i+1))

theorem signedRadixPack_eq_sum (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    signedRadixPack b n f = ∑ i ∈ Finset.range n,f i*b^i := by
  induction n generalizing f with
  | zero => simp [signedRadixPack]
  | succ n ih =>
    rw [signedRadixPack,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring

private theorem signedRadixDigit_eq {B a z : ℤ} (hB : 0 < B)
    (ha : -B ≤ a) (ha' : a < B) :
    (a+2*B*z+B)%(2*B)-B = a := by
  rw [show a+2*B*z+B = a+B+z*(2*B) by ring,Int.add_mul_emod_self_right]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  ring

private theorem signedRadixQuotient_eq {B a z : ℤ} (hB : 0<B)
    (ha : -B ≤ a) (ha' : a < B) :
    (a+2*B*z+B)/(2*B) = z := by
  rw [show a+2*B*z+B = a+B+z*(2*B) by ring,Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

/-- Extract a balanced digit by taking the biased remainder and quotient. -/
def signedRadixRead (half : ℕ) : ℕ → ℤ → ℤ
  | 0,z => (z+(half:ℤ))%(2*(half:ℤ))-(half:ℤ)
  | n+1,z => signedRadixRead half n ((z+(half:ℤ))/(2*(half:ℤ)))

theorem signedRadixRead_pack {B : ℕ} (hB : 0 < B) {n : ℕ} {a : ℕ → ℤ}
    (ha : ∀ i<n, -(B:ℤ) ≤ a i ∧ a i < (B:ℤ))
    {i : ℕ} (hi : i<n) :
    signedRadixRead B i (signedRadixPack (2*(B:ℤ)) n a) = a i := by
  have hB' : (0:ℤ)<(B:ℤ) := by exact_mod_cast hB
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have h₀ := ha 0 (by omega)
    rw [signedRadixPack]
    cases i with
    | zero =>
      rw [signedRadixRead,signedRadixDigit_eq hB' h₀.1 h₀.2]
    | succ i =>
      rw [signedRadixRead,signedRadixQuotient_eq hB' h₀.1 h₀.2]
      exact ih (fun j hj => ha (j+1) (by omega)) (by omega)

#print axioms signedRadixRead_pack

end Nuttall
