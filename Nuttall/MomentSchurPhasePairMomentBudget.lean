import Nuttall.MomentSchurPhaseGeometricMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Nuttall

/-- Scalar step of the pair budget. Here x=A/γ² and s=1−α. For
two equal-modulus columns the prescribed first-moment and variance
bounds imply the coefficient of Z²+2Z used in the phase loss. -/
theorem schurPhase_pairMoment_budget {x s mean variance : ℝ}
    (hx : 0 ≤ x) (hs : 0 < s) (hs₁ : s ≤ 1) (hm₀ : 0 ≤ mean)
    (hm : mean ≤ 2*x/s) (hv : variance ≤ 2*x/s^2) :
    variance + mean^2 + 2*mean ≤ (4*x^2+6*x)/s^2 := by
  have Hsq : mean^2 ≤ (2*x/s)^2 := pow_le_pow_left₀ hm₀ hm 2
  have HT : 2*mean ≤ 4*x/s^2 := by
    calc
      _ ≤ 2*(2*x/s) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 4*x/s := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hs 2) (by nlinarith)
  calc
    _ ≤ 2*x/s^2+(2*x/s)^2+4*x/s^2 := add_le_add (add_le_add hv Hsq) HT
    _ = _ := by ring

/-- Per conjugate pair, convert the bound for the imbalance into
the contribution to the cosine loss. The two identical-ordinate
zero tags account for the factor two on the right. -/
theorem schurPhase_pairLoss_le {A γ ε s Q L : ℝ}
    (hA : 0 ≤ A) (hγ : 0 < γ) (hε : 0 ≤ ε) (hs : 0 < s) (hQ : 0 ≤ Q)
    (hL : L ≤ (ε/γ)^2 * Q / 6)
    (hVar : Q ≤ (4*(A/γ^2)^2+6*(A/γ^2))/s^2) :
    L ≤ ((A^2*(2*ε^2/γ^6)+(3/2:ℝ)*A*(2*ε^2/γ^4))/(3*s^2)) := by
  refine hL.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hVar (sq_nonneg _)) (by norm_num)).trans_eq ?_)
  have hg : γ ≠ 0 := hγ.ne'
  have hg' : s ≠ 0 := hs.ne'
  field_simp [hg,hg']
  ring

#print axioms schurPhase_pairMoment_budget
#print axioms schurPhase_pairLoss_le

end Nuttall
