import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

private noncomputable def normalizedPower (a : ℝ) (j : ℕ) : ℝ :=
  a^j/(j.factorial:ℝ)

private noncomputable def twoStepFactor (a : ℝ) (j : ℕ) : ℝ :=
  a^2/(((j:ℝ)+1)*((j:ℝ)+2))

private theorem twoStepFactor_nonneg (a : ℝ) (j : ℕ) :
    0 ≤ twoStepFactor a j := by unfold twoStepFactor; positivity

private theorem twoStepFactor_antitone (a : ℝ) : Antitone (twoStepFactor a) := by
  intro i j hij
  have H : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold twoStepFactor
  apply div_le_div_of_nonneg_left (sq_nonneg a) (by positivity)
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

private theorem twoStepFactor_mul_power (a : ℝ) (j : ℕ) :
    twoStepFactor a j * normalizedPower a j = normalizedPower a (j+2) := by
  unfold twoStepFactor normalizedPower
  rw [pow_add]
  simp only [show j+2 = Nat.succ (Nat.succ j) by rfl,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  have h₁ : (j:ℝ)+1 ≠ 0 := by positivity
  have h₂ : (j:ℝ)+1+1 ≠ 0 := by positivity
  have hf : (j.factorial:ℝ) ≠ 0 := by positivity
  field_simp [h₁,h₂,hf]
  <;> ring

private noncomputable def powerPrefix (a : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), normalizedPower a j

private theorem factor_mul_prefix_le (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    twoStepFactor a k * powerPrefix a k ≤ powerPrefix a (k+2)-1 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      twoStepFactor a k * normalizedPower a j ≤ normalizedPower a (j+2) := by
    rw [← twoStepFactor_mul_power]
    exact mul_le_mul_of_nonneg_right (twoStepFactor_antitone a (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (by unfold normalizedPower; positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), normalizedPower a (j+2) := by
      rw [powerPrefix,Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    _ ≤ powerPrefix a (k+2)-1 := by
      have h : powerPrefix a (k+2) =
          (∑ j ∈ Finset.range (k+1), normalizedPower a (j+2))+a+1 := by
        unfold powerPrefix
        rw [show k+2+1 = (k+2)+1 by rfl,Finset.sum_range_succ']
        rw [show k+2 = (k+1)+1 by rfl,Finset.sum_range_succ']
        simp only [show ∀ j : ℕ, j+1+1 = j+2 from fun j => rfl,
          normalizedPower,zero_add,pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one]
      rw [h]
      linarith

/-- The two-step factorial recurrence used for the even/odd FFT moment
sums amplifies local bounded rounding errors by at most exp(a). The
rounding bound is an input to this theorem, not an assertion about a
particular floating-point run. -/
theorem fourier_factorial_rounding_error_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (E : ℕ → ℝ) (h₀ : E 0 ≤ δ) (h₁ : E 1 ≤ δ*(1+a))
    (hstep : ∀ k, E (k+2) ≤ a^2/(((k:ℝ)+1)*((k:ℝ)+2))*E k+δ) (k : ℕ) :
    E k ≤ δ*Real.exp a := by
  have hP (k : ℕ) : E k ≤ δ*powerPrefix a k := by
    induction k using Nat.twoStepInduction with
    | zero => simpa [powerPrefix,normalizedPower] using h₀
    | one =>
      have h : powerPrefix a 1 = 1+a := by norm_num [powerPrefix,normalizedPower,Finset.sum_range_succ]
      rwa [h]
    | more k ih _ =>
      have H := factor_mul_prefix_le a ha k
      have hE := mul_le_mul_of_nonneg_left ih (twoStepFactor_nonneg a k)
      have hB := mul_le_mul_of_nonneg_left H hδ
      calc
        E (k+2) ≤ twoStepFactor a k*E k+δ := hstep k
        _ ≤ twoStepFactor a k*(δ*powerPrefix a k)+δ := by linarith
        _ = δ*(twoStepFactor a k*powerPrefix a k)+δ := by ring
        _ ≤ δ*(powerPrefix a (k+2)-1)+δ := by linarith
        _ = δ*powerPrefix a (k+2) := by ring
  exact (hP k).trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg ha (k+1)) hδ)

#print axioms fourier_factorial_rounding_error_le

end Nuttall
