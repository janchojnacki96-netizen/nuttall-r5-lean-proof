import Nuttall.MomentSectorLinearFactorMinors
import Nuttall.MomentSectorQuadraticToeplitzMinors

namespace Nuttall

open Matrix

/-- Linear factors and conjugate quadratic factors in the normalized
product used by the sector argument. -/
inductive SectorFactor
  | linear (ρ : ℝ)
  | quadratic (ρ θ : ℝ)

namespace SectorFactor

noncomputable def coefficients : SectorFactor → ℕ → ℝ
  | .linear ρ => sectorLinearCoefficients ρ
  | .quadratic ρ θ => sectorQuadraticCoefficients ρ θ

def admissible (R : ℕ) : SectorFactor → Prop
  | .linear ρ => 0 < ρ
  | .quadratic ρ θ => 0 < ρ ∧ 0 ≤ θ ∧ ((R:ℝ)+1)*θ < Real.pi

theorem coefficients_zero (f : SectorFactor) : f.coefficients 0 = 1 := by
  cases f <;> rfl

theorem coefficients_one_pos {f : SectorFactor} {R : ℕ} (hR : 1 ≤ R)
    (hf : f.admissible R) : 0 < f.coefficients 1 := by
  cases f with
  | linear ρ => exact hf
  | quadratic ρ θ =>
    obtain ⟨hρ,hθ,hangle⟩ := hf
    have H : (1:ℝ) ≤ R := by exact_mod_cast hR
    have htwo : 2*θ < Real.pi :=
      (mul_le_mul_of_nonneg_right (by linarith only [H] : (2:ℝ) ≤ (R:ℝ)+1) hθ).trans_lt hangle
    have hc : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith only [htwo]⟩
    change 0 < 2*ρ*Real.cos θ
    positivity

/-- Every admissible factor satisfies the same exact finite-minor
condition; shift-zero and shift-one path weights use the preceding
two coefficient facts. -/
theorem toeplitz_minors {f : SectorFactor} {R : ℕ} (hR : 1 ≤ R)
    (hf : f.admissible R) {n m : ℕ} (hn : n ≤ R)
    {row col : Fin n → Fin m} (hr : StrictMono row) (hc : StrictMono col) :
    let A := (upperToeplitz m f.coefficients).submatrix row col
    0 ≤ A.det ∧ ((∀ i, 0 < A i i) → 0 < A.det) := by
  cases f with
  | linear ρ => exact sectorLinearToeplitz_minors hf hr hc
  | quadratic ρ θ =>
    obtain ⟨hρ,hθ,hangle⟩ := hf
    exact sectorQuadraticToeplitz_minors hρ hθ hR hangle hn hr hc

#print axioms toeplitz_minors

end SectorFactor
end Nuttall
