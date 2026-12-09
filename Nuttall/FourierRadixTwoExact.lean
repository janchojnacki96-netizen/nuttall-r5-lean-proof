import Nuttall.FourierExactGridPhase
import Mathlib.Algebra.BigOperators.Intervals

namespace Nuttall

open scoped BigOperators

private theorem sum_range_parity {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (∑ k ∈ Finset.range (2*n), f k) =
      (∑ k ∈ Finset.range n, f (2*k)) + ∑ k ∈ Finset.range n, f (2*k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    simp only [Finset.sum_range_succ]
    ac_rfl

/-- Positive phase finite transform; the supplement's packed sine
weights use this sign and the odd antisymmetric input. -/
noncomputable def radixDFT (n : ℕ) (w : ℂ) (a : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, a k*(w^j)^k

theorem radixDFT_double (n : ℕ) (w : ℂ) (a : ℕ → ℂ) (j : ℕ) :
    radixDFT (2*n) w a j =
      radixDFT n (w^2) (fun k => a (2*k)) j +
        w^j*radixDFT n (w^2) (fun k => a (2*k+1)) j := by
  unfold radixDFT
  rw [sum_range_parity,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    rw [← pow_mul,← pow_mul,← pow_mul]
    congr 2
    ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [pow_succ, ← pow_mul,← pow_mul,← pow_mul]
    have h : j*(2*k) = 2*j*k := by ring
    rw [h]
    ring

/-- Both output halves use one pair of length-n transforms. For the
second half the full transform's twiddle changes sign. -/
theorem radixDFT_double_upper (n : ℕ) (w : ℂ) (a : ℕ → ℂ) (j : ℕ)
    (hw : w^n = -1) :
    radixDFT (2*n) w a (j+n) =
      radixDFT n (w^2) (fun k => a (2*k)) j -
        w^j*radixDFT n (w^2) (fun k => a (2*k+1)) j := by
  have hw₂ : (w^2)^n = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,hw]
    norm_num
  have hper (b : ℕ → ℂ) : radixDFT n (w^2) b (j+n) = radixDFT n (w^2) b j := by
    unfold radixDFT
    rw [pow_add,hw₂,mul_one]
  rw [radixDFT_double,hper,hper,pow_add,hw]
  ring

/-- The length-2n Fourier root squares to the length-n Fourier root. -/
theorem witnessDFTRoot_double_sq {n : ℕ} (hn : n ≠ 0) :
    witnessDFTRoot (2*n)^2 = witnessDFTRoot n := by
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  unfold witnessDFTRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hnc]
  <;> ring

/-- The negative sign in the upper-half butterfly for the actual root. -/
theorem witnessDFTRoot_half_pow {n : ℕ} (hn : n ≠ 0) :
    witnessDFTRoot (2*n)^n = -1 := by
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  unfold witnessDFTRoot
  rw [← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  field_simp [hnc]
  <;> ring

#print axioms radixDFT_double
#print axioms radixDFT_double_upper
#print axioms witnessDFTRoot_double_sq
#print axioms witnessDFTRoot_half_pow

end Nuttall
