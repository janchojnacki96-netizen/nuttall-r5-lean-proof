import Nuttall.PhiBargmannFiniteWeights
import Nuttall.PhiBargmannTailEnvelope

namespace Nuttall

open scoped BigOperators

/-- An exact weighted coefficient estimate implies the sharp
unweighted Frobenius estimate from the manuscript. -/
theorem bargmann_finiteSquares_sqrt_le_tailEnvelope {q X : ℝ} (hq : 4 ≤ q) (hX : 0 ≤ X)
    {p : ℕ} (a : Fin p × Fin p → ℂ)
    (hWeighted : let ρ := 9/(10*q)
      (∑ i, ‖a i‖^2 * ρ^(i.1.val+i.2.val)) ≤
        (1/(1-q^2*ρ^2))*Real.exp (-2*(q-1)*X+2*(q-1)^2*X*ρ/(1+q*ρ))) :
    Real.sqrt (∑ i, ‖a i‖^2) ≤ 3*(10*q/9)^(p-1)*Real.exp (-((q-q⁻¹)/2)*X) := by
  let ρ := 9/(10*q)
  have hc : 0 < q := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1 := by
    dsimp [ρ]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hInv : ρ⁻¹ = 10*q/9 := by
    dsimp [ρ]
    rw [inv_div]
  apply phiBargmann_sqrt_le_tailEnvelope hc hX p
  dsimp only
  have H := bargmann_finiteSquares_le_weighted a hρ hρ'
  rw [hInv] at H
  exact H.trans (mul_le_mul_of_nonneg_left hWeighted (by positivity))

#print axioms bargmann_finiteSquares_sqrt_le_tailEnvelope

end Nuttall
