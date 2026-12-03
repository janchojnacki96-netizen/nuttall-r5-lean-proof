import Nuttall.PointWitnessComplexMomentEnvelope
import Nuttall.WitnessFourierDyadicBudget
import Batteries.Tactic.OpenPrivate

namespace Nuttall

open private exp_mul_log_two from Nuttall.WitnessFourierDyadicBudget

/-- At the cut used by both native meshes, replacing a scaled theta
sample by zero costs less than one unit even at 16000 binary places.
The analytic condition is already satisfied at real distances 3. -/
theorem witness_zero_node_tail_error
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {x a : ℝ} (hx : 3 ≤ |x|) (ha : 0 ≤ a) (ha' : a ≤ 1) {p : ℕ} (hp : p ≤ 16000) :
    ‖(a:ℂ)*phiWitnessComplex (x:ℂ)‖ < (2:ℝ)^(-(p:ℤ)) := by
  have H := witness_complexMoment_exterior_le hpar (t:=0) (L:=0) le_rfl le_rfl
    (by norm_num) 0 (z:=(x:ℂ)) (by simp) (by simpa using hx)
  simp only [witnessComplexMoment,Complex.ofReal_zero,zero_add,pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,mul_one,zero_mul,add_zero,Complex.ofReal_re] at H
  have hx' : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have hK : ‖phiWitnessComplex (x:ℂ)‖ ≤ 228*Real.exp (-60000) :=
    H.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 228*Real.exp (-60000)))
  have hp' : (p:ℝ) ≤ 16000 := by exact_mod_cast hp
  have hlog : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hprod := mul_le_mul hp' hlog (Real.log_nonneg (by norm_num)) (by norm_num : (0:ℝ) ≤ 16000)
  have he : (228:ℝ) ≤ Real.exp 228 := by linarith only [Real.add_one_le_exp (228:ℝ)]
  calc
    ‖(a:ℂ)*phiWitnessComplex (x:ℂ)‖ ≤ ‖phiWitnessComplex (x:ℂ)‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha' (norm_nonneg _)
    _ ≤ 228*Real.exp (-60000) := hK
    _ ≤ Real.exp 228*Real.exp (-60000) := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = Real.exp (228-60000) := by rw [sub_eq_add_neg,Real.exp_add]
    _ < Real.exp (((-(p:ℤ)):ℝ)*Real.log 2) := by
      apply Real.exp_lt_exp.mpr
      push_cast
      nlinarith only [hprod]
    _ = (2:ℝ)^(-(p:ℤ)) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using exp_mul_log_two (-(p:ℤ))

#print axioms witness_zero_node_tail_error

end Nuttall
