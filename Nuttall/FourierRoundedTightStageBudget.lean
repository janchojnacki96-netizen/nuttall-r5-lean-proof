import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

/-- At each stage the error grows by at most A times the previous error
plus C. Taking C at stage zero also absorbs the chopped 1/k seeds. -/
noncomputable def fourierTightStageBudget (N d : ℝ) (h : ℕ) : ℝ :=
  ((8*N^2+2)/d)*(2*(2+8*N/d)^h-1)

theorem fourierTightStageBudget_zero (N d : ℝ) :
    fourierTightStageBudget N d 0 = (8*N^2+2)/d := by
  simp only [fourierTightStageBudget,pow_zero]
  ring

theorem fourierTightStageBudget_step {N d : ℝ} (hN : 0 ≤ N) (hd : 0 < d) (h : ℕ) :
    (2+8*N/d)*fourierTightStageBudget N d h+(8*N/d)*N+2/d ≤
      fourierTightStageBudget N d (h+1) := by
  let C := (8*N^2+2)/d
  let A := 2+8*N/d
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have ha : 2 ≤ A := le_add_of_nonneg_right (by positivity)
  have he : (8*N/d)*N+2/d = C := by dsimp [C]; rw [add_div]; ring
  change A*(C*(2*A^h-1))+(8*N/d)*N+2/d ≤ C*(2*A^(h+1)-1)
  rw [pow_succ]
  calc
    _ = C*(2*(A^h*A)-A+1) := by linarith only [he,
      show A*(C*(2*A^h-1))+C=C*(2*(A^h*A)-A+1) by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [ha]) hc

/-- Under d ≥ 8N², the rounded Fourier stage error is O(N³/d).
This leaves room for the separate normalization and floor operation
within a 64N³/d node-weight allowance. -/
theorem fourierTightStageBudget_final {d : ℝ} (hd : 0 < d) (h : ℕ)
    (hFine : 8*((2:ℝ)^h)^2 ≤ d) :
    fourierTightStageBudget ((2:ℝ)^h) d h ≤ 40*((2:ℝ)^h)^3/d := by
  let N := (2:ℝ)^h
  let x := 4*N/d
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num)
  have hx : 0 ≤ x := by dsimp [x,N]; positivity
  have hhn : (h:ℝ) ≤ N := by
    have H := (Nat.lt_two_pow_self (n:=h)).le
    change (h:ℝ) ≤ (2:ℝ)^h
    exact_mod_cast H
  have hsmall : (h:ℝ)*x ≤ 1/2 := by
    calc
      _ ≤ N*x := mul_le_mul_of_nonneg_right hhn hx
      _ = (4*N^2)/d := by dsimp [x]; ring
      _ ≤ _ := (div_le_iff₀ hd).mpr (by linarith only [hFine])
  have hex : (1+x)^h ≤ 2 := by
    have h₁ : 1+x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
    calc
      _ ≤ (Real.exp x)^h := pow_le_pow_left₀ (by positivity) h₁ h
      _ = Real.exp ((h:ℝ)*x) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (Real.log 2) := by
        apply Real.exp_le_exp.mpr
        exact hsmall.trans (by
          have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
          norm_num at H ⊢
          exact H)
      _ = _ := Real.exp_log (by norm_num)
  have ha : (2+8*N/d)^h ≤ N*2 := by
    rw [show 2+8*N/d = 2*(1+x) by dsimp [x]; ring,mul_pow]
    exact mul_le_mul_of_nonneg_left hex (by positivity)
  have hc : (8*N^2+2)/d ≤ 10*N^2/d := by
    apply div_le_div_of_nonneg_right _ hd.le
    have H : 1 ≤ N^2 := one_le_pow₀ hN
    linarith only [H]
  change ((8*N^2+2)/d)*(2*(2+8*N/d)^h-1) ≤ _
  calc
    _ ≤ ((8*N^2+2)/d)*(4*N) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha]) (by positivity)
    _ ≤ (10*N^2/d)*(4*N) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by change _ = 40*N^3/d; ring

#print axioms fourierTightStageBudget_zero
#print axioms fourierTightStageBudget_step
#print axioms fourierTightStageBudget_final

end Nuttall
