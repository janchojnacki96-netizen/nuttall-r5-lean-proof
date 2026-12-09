import Nuttall.MomentSchurPhasePairAggregate
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

namespace Nuttall

open scoped BigOperators

/-- In a nonnegative weighted law, the squared argument of one
zero factor turns the pair imbalance's variance into a loss. -/
theorem schurPhase_pair_angle_loss {P : Type*} [Fintype P]
    (w D : P → ℝ) (hw : ∀ p, 0≤w p)
    {θ γ ε Q : ℝ} (hγ : 0<γ) (hε : 0≤ε) (hθ : |θ|≤ε/γ)
    (hD : (∑ p, w p*(D p)^2)≤Q/3) :
    (∑ p, w p*(θ*D p)^2)/2 ≤ (ε/γ)^2*Q/6 := by
  have hθ₂ : θ^2≤(ε/γ)^2 := by
    rw [← sq_abs θ]
    exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  have H (p : P) : w p*(θ*D p)^2≤(ε/γ)^2*(w p*(D p)^2) := by
    calc
      _ = θ^2*(w p*(D p)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hθ₂ (mul_nonneg (hw p) (sq_nonneg _))
  have J := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => H p)
  rw [← Finset.mul_sum] at J
  have K := mul_le_mul_of_nonneg_left hD (sq_nonneg (ε/γ))
  refine (div_le_div_of_nonneg_right (J.trans K) (by norm_num)).trans_eq ?_
  ring

#print axioms schurPhase_pair_angle_loss

end Nuttall
