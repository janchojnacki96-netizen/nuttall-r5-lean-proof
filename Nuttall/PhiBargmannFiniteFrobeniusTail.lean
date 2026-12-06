import Nuttall.PhiBargmannFiniteNormalizedEnergy
import Nuttall.PhiBargmannEnergyScaling
import Nuttall.PhiBargmannScaledExpectation
import Nuttall.PhiBargmannWeightedEnvelope

namespace Nuttall

open scoped BigOperators

/-- Frobenius bound for the leading block of the normalized coefficients
of the individual theta summand, with the manuscript's sharp radius. -/
theorem phiBargmann_finiteFrobenius_le {q X : ℝ} (hq : 4 ≤ q) (hX : 0 ≤ X) (p : ℕ) :
    let A := -(q-1)*X
    let B := -(q-1)*Real.sqrt X
    let C := -q
    Real.sqrt (∑ i : Fin p × Fin p,
      ‖bargmannNormalizedCoefficient A B C (i.1.val,i.2.val)‖^2) ≤
      3*(10*q/9)^(p-1)*Real.exp (-((q-q⁻¹)/2)*X) := by
  intro A B C
  have hq₀ : 0 < q := by linarith
  let ρ := 9/(10*q)
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hqρ : q*ρ = 9/10 := by
    dsimp [ρ]
    field_simp [hq₀.ne'] <;> ring
  have hC : |C*ρ| < 1 := by
    dsimp [C]
    rw [neg_mul,hqρ]
    norm_num
  let e : (Fin p × Fin p) ↪ (ℕ × ℕ) := ⟨fun i => (i.1.val,i.2.val), by
    intro i j h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  have K := bargmann_finite_normalizedEnergy_le A (B*Real.sqrt ρ) (C*ρ) hC
    (Finset.univ.map e)
  rw [Finset.sum_map] at K
  have K' : (∑ i : Fin p × Fin p,
      ‖bargmannNormalizedCoefficient A (B*Real.sqrt ρ) (C*ρ) (i.1.val,i.2.val)‖^2) ≤
        bargmannGaussianExpectation A (B*Real.sqrt ρ) (C*ρ) := K
  simp_rw [bargmannNormalizedCoefficient_scale_norm_sq _ _ _ hρ] at K'
  have hB : B*Real.sqrt ρ = -(q-1)*Real.sqrt (X*ρ) := by
    dsimp [B]
    rw [Real.sqrt_mul hX,mul_assoc]
  have hC' : C*ρ = -(q*ρ) := by dsimp [C]; ring
  rw [hB,hC'] at K'
  exact bargmann_finiteSquares_sqrt_le_tailEnvelope hq hX
    (fun i : Fin p × Fin p => bargmannNormalizedCoefficient A B C (i.1.val,i.2.val))
    (K'.trans_eq (phiBargmann_scaledExpectation_eq hq₀ hX))

#print axioms phiBargmann_finiteFrobenius_le

end Nuttall
