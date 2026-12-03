import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

/-- A nonnegative per-stage error recurrence. The shift by the additive
error absorbs all geometric inhomogeneous terms when the stage factor is
at least two. -/
theorem fourierStageError_le {E : ℕ → ℝ} {a B : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B)
    (hstep : ∀ i, E (i+1) ≤ a*E i+B) (k : ℕ) :
    E k + B ≤ a^k * (E 0 + B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      E (k+1)+B ≤ (a*E k+B)+B := add_le_add_left (hstep k) _
      _ ≤ a*(E k+B) := by nlinarith
      _ ≤ a*(a^k*(E 0+B)) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = a^(k+1)*(E 0+B) := by rw [pow_succ]; ring

/-- If the multiplicative overhead of each FFT stage is small enough,
at most h stages amplify an initial error by at most 2·2^h. -/
theorem fourierStageFactor_le (h : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : (h:ℝ)*η ≤ 1) :
    (2+η)^h ≤ 2*(2:ℝ)^h := by
  have hbase : 1+η/2 ≤ Real.exp (η/2) := by
    simpa only [add_comm] using Real.add_one_le_exp (η/2)
  have he : Real.exp ((h:ℝ)*(η/2)) ≤ 2 := by
    calc
      Real.exp ((h:ℝ)*(η/2)) ≤ Real.exp (1/2) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 2 := by
        have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
          have hr := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
          norm_num at hr ⊢
          exact hr
        calc
          Real.exp (1/2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hlog
          _ = 2 := Real.exp_log (by norm_num)
  calc
    (2+η)^h = (2:ℝ)^h*(1+η/2)^h := by rw [← mul_pow]; congr 1; ring
    _ ≤ (2:ℝ)^h*(Real.exp (η/2))^h :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbase h) (by positivity)
    _ = (2:ℝ)^h*Real.exp ((h:ℝ)*(η/2)) := by rw [← Real.exp_nat_mul]
    _ ≤ 2*(2:ℝ)^h := by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^h by positivity)

private theorem natCast_le_two_pow (h : ℕ) : (h:ℝ) ≤ (2:ℝ)^h := by
  induction h with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    have hK : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    linarith

/-- The finite accumulation estimate for the stated FFT stage error model.
Verification of the concrete twiddle products and local rounded steps is
separate. -/
theorem fourierFixedPointError_le (h : ℕ) {δ : ℝ} (hd : 0 ≤ δ)
    (hsmall : 10*((2:ℝ)^h)^2*δ ≤ 1) (E : ℕ → ℝ)
    (h₀ : 0 ≤ E 0) (h₁ : E 0 ≤ 2*δ)
    (hstep : ∀ i, E (i+1) ≤
      (2+10*(2:ℝ)^h*δ)*E i+ (10*((2:ℝ)^h)^2*δ+2*δ)) :
    E h ≤ 40*((2:ℝ)^h)^3*δ := by
  let N := (2:ℝ)^h
  have hN : 1 ≤ N := one_le_pow₀ (by norm_num) (n:=h)
  have hh : (h:ℝ) ≤ N := natCast_le_two_pow h
  let η := 10*N*δ
  let B := 10*N^2*δ+2*δ
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsmall' : (h:ℝ)*η ≤ 1 := by
    calc
      (h:ℝ)*η ≤ N*η := mul_le_mul_of_nonneg_right hh hη
      _ = 10*N^2*δ := by dsimp [η]; ring
      _ ≤ 1 := hsmall
  have hC : 0 ≤ E 0+B := add_nonneg h₀ hB
  have hC' : E 0+B ≤ 14*N^2*δ := by
    have hu : δ ≤ N^2*δ := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hN (n:=2)) hd
    dsimp [B]
    linarith
  calc
    E h ≤ E h+B := by linarith
    _ ≤ (2+η)^h * (E 0+B) := fourierStageError_le (by linarith) hB hstep h
    _ ≤ (2*N)*(E 0+B) := mul_le_mul_of_nonneg_right
      (fourierStageFactor_le h hη hsmall') hC
    _ ≤ (2*N)*(14*N^2*δ) := mul_le_mul_of_nonneg_left hC' (by positivity)
    _ ≤ 40*N^3*δ := by
      have hp : 0 ≤ N^3*δ := by positivity
      nlinarith

#print axioms fourierFixedPointError_le

end Nuttall
