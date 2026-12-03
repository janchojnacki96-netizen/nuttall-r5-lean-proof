import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

/-- At the radius 9/(10q), the exact Gaussian moment is bounded by the
square of the manuscript's scalar exponential envelope. -/
theorem phiBargmannGaussianMoment_le {q X : ℝ} (hq : 0 < q) (hX : 0 ≤ X) :
    let ρ := 9/(10*q)
    (1/(1-q^2*ρ^2))*Real.exp (-2*(q-1)*X+2*(q-1)^2*X*ρ/(1+q*ρ)) ≤
      9*Real.exp (-(q-q⁻¹)*X) := by
  intro ρ
  have Hρ : q*ρ = 9/10 := by
    dsimp [ρ]
    field_simp [hq.ne']
  have Hρ' : q^2*ρ^2 = (9/10:ℝ)^2 := by rw [← mul_pow,Hρ]
  have E :
      -2*(q-1)*X+2*(q-1)^2*X*ρ/(1+q*ρ) =
        -(q-q⁻¹)*X-(q-1)^2*X/(19*q) := by
    rw [Hρ]
    dsimp [ρ]
    field_simp [hq.ne'] <;> ring
  rw [Hρ',E]
  apply mul_le_mul
  · norm_num
  · apply Real.exp_le_exp.mpr
    exact sub_le_self _ (div_nonneg (mul_nonneg (sq_nonneg _) hX) (by positivity))
  · exact (Real.exp_pos _).le
  · norm_num

/-- Remove the radius weights from a squared coefficient bound. This
is the exact estimate used by the existing scalar tail summation. -/
theorem phiBargmann_sqrt_le_tailEnvelope {q X M : ℝ} (hq : 0 < q) (hX : 0 ≤ X)
    (p : ℕ)
    (hM : let ρ := 9/(10*q)
      M ≤ (10*q/9)^(2*(p-1)) *
        ((1/(1-q^2*ρ^2))*Real.exp (-2*(q-1)*X+2*(q-1)^2*X*ρ/(1+q*ρ)))) :
    Real.sqrt M ≤ 3*(10*q/9)^(p-1)*Real.exp (-((q-q⁻¹)/2)*X) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hM.trans ?_⟩
  have H := mul_le_mul_of_nonneg_left (phiBargmannGaussianMoment_le hq hX)
    (show 0 ≤ (10*q/9)^(2*(p-1)) by positivity)
  refine H.trans_eq ?_
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm (p-1) 2,
    ← Real.exp_nat_mul]
  have E : (2:ℝ) * (-((q-q⁻¹)/2)*X) = -(q-q⁻¹)*X := by ring
  push_cast
  rw [E]
  ring

#print axioms phiBargmann_sqrt_le_tailEnvelope

end Nuttall
