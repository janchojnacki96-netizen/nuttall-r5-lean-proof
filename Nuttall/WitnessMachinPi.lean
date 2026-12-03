import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Rat.Cast.Order

namespace Nuttall

open scoped BigOperators

private def witnessArctanApprox (x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, (-1:ℚ)^j*x^(2*j+1)/((2*j+1:ℕ):ℚ)

/-- A rational Machin approximation, at a freely chosen precision.
It is independent of any floating-point source of pi. -/
def witnessMachinPi (n : ℕ) : ℚ :=
  16*witnessArctanApprox (1/5) n-4*witnessArctanApprox (1/239) n

private theorem abs_witnessArctanApprox_error {x : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 1/5) (n : ℕ) :
    |Real.arctan (x:ℝ)-(witnessArctanApprox x n:ℝ)| ≤
      2*(1/5:ℝ)^(2*n+1) := by
  let f (j : ℕ) : ℝ := (-1:ℝ)^j*(x:ℝ)^(2*j+1)/((2*j+1:ℕ):ℝ)
  let A := (1/5:ℝ)^(2*n+1)
  have h₀ : 0 ≤ (x:ℝ) := by exact_mod_cast hx
  have h₁ : (x:ℝ) ≤ 1/5 := by
    have H : (x:ℝ) ≤ ((1/5:ℚ):ℝ) := Rat.cast_le.mpr hx'
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using H
  have hsum : HasSum f (Real.arctan (x:ℝ)) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs,abs_of_nonneg h₀]; linarith)
  have hsplit := hsum.summable.sum_add_tsum_nat_add n
  rw [hsum.tsum_eq] at hsplit
  have hf : (witnessArctanApprox x n:ℝ) = ∑ j ∈ Finset.range n, f j := by
    unfold witnessArctanApprox f
    push_cast <;> rfl
  rw [hf,← hsplit,add_sub_cancel_left,← Real.norm_eq_abs]
  have hdom (j : ℕ) : ‖f (j+n)‖ ≤ A*(1/25:ℝ)^j := by
    change |f (j+n)| ≤ _
    unfold f
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (pow_nonneg h₀ _),abs_of_nonneg (by positivity : 0≤((2*(j+n)+1:ℕ):ℝ))]
    calc
      _ ≤ (x:ℝ)^(2*(j+n)+1) := div_le_self (by positivity) (by exact_mod_cast (show 1≤2*(j+n)+1 by omega))
      _ ≤ (1/5:ℝ)^(2*(j+n)+1) := pow_le_pow_left₀ h₀ h₁ _
      _ = _ := by
        dsimp [A]
        rw [show 2*(j+n)+1 = (2*n+1)+2*j by omega,pow_add,pow_mul]
        norm_num
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/25)
    (by norm_num : (1/25:ℝ)<1)
  have hG : HasSum (fun j : ℕ => A*(1/25:ℝ)^j) (A/(1-1/25)) := by
    have H := hg.hasSum.mul_left A
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/25)
      (by norm_num : (1/25:ℝ)<1),← div_eq_mul_inv] at H
    exact H
  exact (tsum_of_norm_bounded hG hdom).trans (by
    rw [div_eq_mul_inv,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by dsimp [A]; positivity))

/-- The witness rational deviates from pi by at most 2^(3-4*n).
This supplies exact high-precision pi input for directed interval
evaluation, independently of the archived MPFR run. -/
theorem abs_witnessMachinPi_error (n : ℕ) :
    |Real.pi-(witnessMachinPi n:ℝ)| ≤ (2:ℝ)^(3-4*(n:ℤ)) := by
  have h5 := abs_witnessArctanApprox_error (x:=1/5) (by norm_num) (by norm_num) n
  have h239 := abs_witnessArctanApprox_error (x:=1/239) (by norm_num) (by norm_num) n
  have hp := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hp' : Real.pi = 16*Real.arctan (1/5)-4*Real.arctan (1/239) := by
    rw [one_div,one_div]
    linarith only [hp]
  rw [witnessMachinPi,hp']
  push_cast
  norm_num only at h5 h239
  rw [show 16*Real.arctan (1/5)-4*Real.arctan (1/239)-
      (16*(witnessArctanApprox (1/5) n:ℝ)-4*(witnessArctanApprox (1/239) n:ℝ)) =
      16*(Real.arctan (1/5)-(witnessArctanApprox (1/5) n:ℝ))-
      4*(Real.arctan (1/239)-(witnessArctanApprox (1/239) n:ℝ)) by ring]
  calc
    _ ≤ |16*(Real.arctan (1/5)-(witnessArctanApprox (1/5) n:ℝ))|+
        |4*(Real.arctan (1/239)-(witnessArctanApprox (1/239) n:ℝ))| := by
      simpa using abs_sub_le
        (16*(Real.arctan (1/5)-(witnessArctanApprox (1/5) n:ℝ))) (0:ℝ)
        (4*(Real.arctan (1/239)-(witnessArctanApprox (1/239) n:ℝ)))
    _ ≤ 40*(1/5:ℝ)^(2*n+1) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤16),abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
      nlinarith only [h5,h239]
    _ = 8*(1/25:ℝ)^n := by rw [pow_succ,pow_mul]; norm_num <;> ring
    _ ≤ 8*(1/16:ℝ)^n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = _ := by
      rw [show (1/16:ℝ)=(2:ℝ)^(-4:ℤ) by norm_num,
        ← zpow_natCast,← zpow_mul,show (8:ℝ)=(2:ℝ)^(3:ℤ) by norm_num,
        ← zpow_add₀ (by norm_num : (2:ℝ)≠0)]
      congr 1 <;> ring

#print axioms abs_witnessMachinPi_error

end Nuttall
