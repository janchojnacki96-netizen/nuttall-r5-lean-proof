import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Nuttall

/-- The variable attached to a zero with horizontal displacement `δ`
from the critical line and ordinate `γ`. No assertion about actual
zeta zeros is needed for these identities. -/
noncomputable def sectorZeroVariable (δ γ : ℝ) : ℂ :=
  -((⟨δ, γ⟩ : ℂ)^2)⁻¹

/-- The conjugate-pair quadratic uses the real part and squared modulus
of the variable, not a choice of branch for its complex argument. -/
theorem sectorZeroVariable_coefficients {δ γ : ℝ} (hγ : 0 < γ) :
    (sectorZeroVariable δ γ).re =
        (1 / (δ^2 + γ^2)) * Real.cos (2 * |Real.arctan (δ/γ)|) ∧
      Complex.normSq (sectorZeroVariable δ γ) =
        (1 / (δ^2 + γ^2))^2 := by
  let z : ℂ := ⟨δ, γ⟩
  have hn : Complex.normSq z = δ^2 + γ^2 := by
    change δ*δ + γ*γ = δ^2 + γ^2
    ring
  have hz : (z^2).re = δ^2 - γ^2 := by
    rw [pow_two, Complex.mul_re]
    change δ*δ - γ*γ = δ^2 - γ^2
    ring
  have H : 0 < δ^2 + γ^2 := by positivity
  have H' : 0 < 1 + (δ/γ)^2 := by positivity
  change (-((z^2)⁻¹)).re = _ ∧ Complex.normSq (-((z^2)⁻¹)) = _
  constructor
  · rw [Complex.neg_re, Complex.inv_re, hz, map_pow, hn,
      Real.cos_two_mul, Real.cos_abs, Real.cos_sq_arctan]
    field_simp [H.ne', H'.ne', hγ.ne']
    <;> ring
  · rw [Complex.normSq_neg, Complex.normSq_inv, map_pow, hn, one_div, inv_pow]

/-- On the line, the corresponding linear coefficient is a strictly
positive real number. -/
theorem sectorZeroVariable_on_line {γ : ℝ} (hγ : 0 < γ) :
    (sectorZeroVariable 0 γ).re = 1 / γ^2 ∧
    0 < (sectorZeroVariable 0 γ).re := by
  have H := (sectorZeroVariable_coefficients (δ:=0) hγ).1
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, zero_div,
    Real.arctan_zero, abs_zero, mul_zero, Real.cos_zero, mul_one] at H
  exact ⟨H, H ▸ (by positivity : 0 < 1 / γ^2)⟩

#print axioms sectorZeroVariable_coefficients
#print axioms sectorZeroVariable_on_line

end Nuttall
