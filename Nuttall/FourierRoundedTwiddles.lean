import Nuttall.FourierRoundedProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Nuttall

open Complex

/-- Repeated twiddle multiplication using the same signed grid-floor
operation as the integer Fourier butterflies. -/
def FourierGridPair.powers (d : ℤ) (w : FourierGridPair) : ℕ → FourierGridPair
  | 0 => ⟨d, 0⟩
  | n+1 => (powers d w n).roundedProduct d w

private theorem norm_rounded_twiddle_step {d : ℤ} (hd : 0 < d)
    {w : ℂ} (hw : ‖w‖ = 1) (a v : FourierGridPair) (n : ℕ) {η : ℝ}
    (hη : ‖v.decode d-w‖ ≤ η) :
    ‖(a.roundedProduct d v).decode d - w^(n+1)‖ ≤
      (1+η)*‖a.decode d-w^n‖+η+2/(d:ℝ) := by
  have hv : ‖v.decode d‖ ≤ 1+η := by
    calc
      ‖v.decode d‖ = ‖w+(v.decode d-w)‖ := by congr 1; ring
      _ ≤ ‖w‖+‖v.decode d-w‖ := norm_add_le _ _
      _ ≤ _ := by rw [hw]; exact add_le_add le_rfl hη
  rw [pow_succ]
  calc
    _ = ‖((a.roundedProduct d v).decode d-a.decode d*v.decode d) +
           ((a.decode d-w^n)*v.decode d + w^n*(v.decode d-w))‖ := by congr 1; ring
    _ ≤ ‖(a.roundedProduct d v).decode d-a.decode d*v.decode d‖ +
      (‖(a.decode d-w^n)*v.decode d‖+‖w^n*(v.decode d-w)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ 2/(d:ℝ)+(‖a.decode d-w^n‖*(1+η)+1*η) := by
      rw [norm_mul,norm_mul,norm_pow,hw,one_pow]
      exact add_le_add (norm_roundedProduct_error hd a v)
        (add_le_add (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hη zero_le_one))
    _ = _ := by ring

/-- At most N grid-rounded powers of a unit root have error at most
8N/d if the initial grid enclosure has error at most 2/d and N/d is
small. This supplies a strict margin below the paper's 10N/d allowance. -/
theorem norm_rounded_twiddle_powers {d : ℤ} (hd : 0 < d)
    {w : ℂ} (hw : ‖w‖ = 1) (v : FourierGridPair)
    (hη : ‖v.decode d-w‖ ≤ 2/(d:ℝ)) {N : ℕ}
    (hsmall : (N:ℝ)* (2/(d:ℝ)) ≤ 1/2)
    {j : ℕ} (hj : j ≤ N) :
    ‖(FourierGridPair.powers d v j).decode d - w^j‖ ≤ 8*(N:ℝ)/(d:ℝ) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  let η : ℝ := 2/(d:ℝ)
  let A : ℝ := 1+η
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_right hη₀
  have hbound (k : ℕ) :
      ‖(FourierGridPair.powers d v k).decode d - w^k‖ ≤ A^k*((k:ℝ)*(2*η)) := by
    induction k with
    | zero =>
      have h₀ : (FourierGridPair.powers d v 0).decode d = 1 := by
        apply Complex.ext <;> simp [FourierGridPair.powers,FourierGridPair.decode,hdR.ne']
      simp [h₀]
    | succ k ih =>
      have hpow : 1 ≤ A^(k+1) := one_le_pow₀ hA
      calc
        _ ≤ A*‖(FourierGridPair.powers d v k).decode d-w^k‖+η+η :=
          norm_rounded_twiddle_step hd hw _ v k hη
        _ ≤ A*(A^k*((k:ℝ)*(2*η)))+η+η :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hA)) le_rfl) le_rfl
        _ = A^(k+1)*((k:ℝ)*(2*η))+(2*η) := by rw [pow_succ]; ring
        _ ≤ A^(k+1)*((k:ℝ)*(2*η))+A^(k+1)*(2*η) :=
          add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg (by norm_num) hη₀) hpow)
        _ = _ := by rw [Nat.cast_succ]; ring
  have hjR : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast hj
  have hExp : A^j ≤ 2 := by
    have H : A ≤ Real.exp η := by
      simpa only [A,add_comm] using Real.add_one_le_exp η
    calc
      _ ≤ (Real.exp η)^j := pow_le_pow_left₀ (zero_le_one.trans hA) H j
      _ = Real.exp ((j:ℝ)*η) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (1/2) := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right hjR hη₀).trans hsmall)
      _ ≤ 2 := by
        calc
          _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by
            have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
            norm_num at H ⊢
            exact H)
          _ = 2 := Real.exp_log (by norm_num)
  calc
    _ ≤ A^j*((j:ℝ)*(2*η)) := hbound j
    _ ≤ 2*((N:ℝ)*(2*η)) :=
      mul_le_mul hExp (mul_le_mul_of_nonneg_right hjR (by positivity))
        (by positivity) (by norm_num)
    _ = _ := by dsimp [η]; ring

#print axioms norm_rounded_twiddle_powers

end Nuttall
