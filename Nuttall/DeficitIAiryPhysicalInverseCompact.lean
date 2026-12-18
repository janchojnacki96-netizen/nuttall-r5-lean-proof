import Nuttall.DeficitIAiryPhysicalModel
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! No large-variable expansion is used at the Airy origin. The
rotated entire columns and exact determinant 1 make the sector inverse
continuous on the whole plane and bounded uniformly over four sectors. -/
namespace Nuttall.DeficitI.Airy
open Complex Metric Set
open scoped Matrix.Norms.Operator
noncomputable section

theorem physicalAiryMatrix_continuous_sector (s : Sector) :
    Continuous (fun z => physicalAiryMatrix z s) := by
  have hrot (j : ℕ) : Differentiable ℂ (rotated AiVertical j) := by
    intro z
    exact ((AiVertical_entire _).comp z (differentiableAt_id.const_mul _)).const_mul _
  have hder (j : ℕ) : Continuous (deriv (rotated AiVertical j)) :=
    continuous_iff_continuousAt.mpr
      (fun z => ((hrot j).analyticAt z).deriv.continuousAt)
  have hcol (j : ℕ) : Continuous (airyColumn AiVertical j) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z : ℂ => (Real.sqrt (2 * Real.pi) : ℂ) * rotated AiVertical j z)
      exact continuous_const.mul (hrot j).continuous
    · change Continuous (fun z : ℂ =>
          (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I * deriv (rotated AiVertical j) z))
      exact continuous_const.mul (continuous_const.mul (hder j))
  have hc {A B : ℂ → Col} (hA : Continuous A) (hB : Continuous B) :
      Continuous (fun z => columns (A z) (B z)) := by
    apply continuous_matrix
    intro i j
    fin_cases j
    · change Continuous ((fun v : Col => v i) ∘ A)
      exact (continuous_apply i).comp hA
    · change Continuous ((fun v : Col => v i) ∘ B)
      exact (continuous_apply i).comp hB
  cases s
  · exact hc (hcol 0) (hcol 2).neg
  · exact hc (hcol 1).neg (hcol 2).neg
  · exact hc (hcol 2).neg (hcol 1)
  · exact hc (hcol 0) (hcol 1)

theorem physicalAiryMatrix_inverse_continuous_sector (s : Sector) :
    Continuous (fun z => (physicalAiryMatrix z s)⁻¹) := by
  have h := (physicalAiryMatrix_continuous_sector s).matrix_adjugate
  convert h using 1
  funext z
  rw [Matrix.inv_def,physicalAiryMatrix_det,Ring.inverse_one,one_smul]

/-- The same finite constant works in each sector and up to ζ=0. -/
theorem physicalAiryMatrix_inverse_bound_closedBall (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : Sector) (z : ℂ), ‖z‖ ≤ R → ‖(physicalAiryMatrix z s)⁻¹‖ ≤ M := by
  have h (s : Sector) := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    (physicalAiryMatrix_inverse_continuous_sector s).continuousOn
  obtain ⟨m₀,h₀⟩ := h .upperRight
  obtain ⟨m₁,h₁⟩ := h .upperLeft
  obtain ⟨m₂,h₂⟩ := h .lowerLeft
  obtain ⟨m₃,h₃⟩ := h .lowerRight
  refine ⟨max 0 (max (max m₀ m₁) (max m₂ m₃)),le_max_left _ _,?_⟩
  intro s z hz
  have hz' : z ∈ closedBall (0:ℂ) R := by simpa only [mem_closedBall,dist_zero_right] using hz
  apply le_trans _ (le_max_right _ _)
  cases s
  · exact (h₀ z hz').trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h₁ z hz').trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h₂ z hz').trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₃ z hz').trans ((le_max_right _ _).trans (le_max_right _ _))

end
end Nuttall.DeficitI.Airy

#print axioms Nuttall.DeficitI.Airy.physicalAiryMatrix_continuous_sector
#print axioms Nuttall.DeficitI.Airy.physicalAiryMatrix_inverse_continuous_sector
#print axioms Nuttall.DeficitI.Airy.physicalAiryMatrix_inverse_bound_closedBall
