import Nuttall.MomentSectorZeroPair
import Nuttall.MomentSectorFactorSequence

namespace Nuttall

/-- The factor extracted from a critical-line zero. -/
noncomputable def sectorZeroLineFactor (γ : ℝ) : SectorFactor :=
  .linear (1/γ^2)

/-- The real factor extracted from a conjugate pair. -/
noncomputable def sectorZeroPairFactor (δ γ : ℝ) : SectorFactor :=
  .quadratic (1/(δ^2+γ^2)) (2*|Real.arctan (δ/γ)|)

theorem sectorZeroLineFactor_admissible (R : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (sectorZeroLineFactor γ).admissible R := by
  change 0 < (1:ℝ)/γ^2
  positivity

theorem sectorZeroPairFactor_admissible (R : ℕ) {δ γ : ℝ} (hγ : 0 < γ)
    (hθ : ((R:ℝ)+1)*(2*|Real.arctan (δ/γ)|) < Real.pi) :
    (sectorZeroPairFactor δ γ).admissible R := by
  change 0 < (1:ℝ)/(δ^2+γ^2) ∧ 0 ≤ 2*|Real.arctan (δ/γ)| ∧ _
  exact ⟨by positivity,by positivity,hθ⟩

theorem sectorZeroLineFactor_linear {γ : ℝ} (hγ : 0 < γ) :
    (sectorZeroLineFactor γ).coefficients 1 = (sectorZeroVariable 0 γ).re :=
  (sectorZeroVariable_on_line hγ).1.symm

/-- The first two coefficients agree with those of the product of the
two conjugate linear factors. -/
theorem sectorZeroPairFactor_coefficients {δ γ : ℝ} (hγ : 0 < γ) :
    (sectorZeroPairFactor δ γ).coefficients 1 = 2*(sectorZeroVariable δ γ).re ∧
    (sectorZeroPairFactor δ γ).coefficients 2 = Complex.normSq (sectorZeroVariable δ γ) := by
  obtain ⟨hre,hnorm⟩ := sectorZeroVariable_coefficients (δ:=δ) hγ
  constructor
  · change 2*(1/(δ^2+γ^2))*Real.cos (2*|Real.arctan (δ/γ)|) = _
    rw [hre,mul_assoc]
  · exact hnorm.symm

#print axioms sectorZeroPairFactor_admissible
#print axioms sectorZeroPairFactor_coefficients

end Nuttall
