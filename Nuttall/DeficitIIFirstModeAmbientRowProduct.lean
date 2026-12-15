import Nuttall.DeficitIIFirstModeAmbientCircleBanks
import Nuttall.DeficitIPhysicalTipHRowNorm

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot OuterReflection LensCommonCollar Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator BigOperators
noncomputable section

private theorem component_le_row_norm (X : Fin 2 → ℂ) (j : Fin 2) :
    ‖X j‖ ≤ ‖Matrix.replicateRow (Fin 1) X‖ := by
  have hrow : ‖Matrix.replicateRow (Fin 1) X‖ = ∑ i, ‖X i‖ :=
    Matrix.linfty_opNorm_replicateRow (ι := Fin 1) X
  rw [hrow,Fin.sum_univ_two]
  fin_cases j
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Assemble the three fixed literal lens tags and both physical model
caps into one ambient bound on the selected stopped row. -/
theorem firstMode_stopped_H_ambient_circle_of_row_and_inverse_caps
    (stop : D10ActualStoppedContour)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (tip : Bool) (z₀ : ℂ) (j : Fin 2)
    (hOther : (stop.E (!tip)).ρ < ‖z₀-(stop.E (!tip)).chart.tip‖) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) ρ a b d χ (stop.F true) φ
    let P := fun z => if tip then PU z else lowerParametrixReflection PU z
    let S := fun tag z => firstModeLensRow tag q p a b u h R lam d ε χ c ell z
    let N := firstModeOuterModelInv a b d χ
    (∃ Bs : ℝ, ∀ᶠ z in 𝓝 z₀, z ∉ range (physicalMomentPoint a b χ) →
      ∀ tag, ‖S tag z 0‖+‖S tag z 1‖ ≤ Bs) →
    (∃ Bp Bn : ℝ, ∀ᶠ z in 𝓝 z₀, z ∉ range (physicalMomentPoint a b χ) →
      ‖(P z)⁻¹‖ ≤ Bp ∧ ‖N z‖ ≤ Bn) →
    ∃ B ≥ 0, ∀ᶠ z in 𝓝 z₀, z ∉ range (physicalMomentPoint a b χ) →
      ‖(firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j‖ ≤ B := by
  intro φ PU P S N hS hPN
  obtain ⟨Bs,hBs⟩ := hS
  obtain ⟨Bp,Bn,hBpn⟩ := hPN
  apply firstMode_stopped_H_ambient_circle_of_fixed_bank_caps
    stop q p a b u h R lam d ε ρ χ c ell tip z₀ j hOther
  intro tag
  refine ⟨max (Bs*Bp) (Bs*Bn),?_⟩
  filter_upwards [hBs,hBpn] with z hzS hzPN
  intro hzoff
  have hBs₀ : 0 ≤ Bs := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hzS hzoff tag)
  constructor
  · have H := (component_le_row_norm (Matrix.vecMul (S tag z) (P z)⁻¹) j).trans
      (physicalTip_row_mul_norm_le (S tag z) (P z)⁻¹)
    exact (H.trans (mul_le_mul (hzS hzoff tag) (hzPN hzoff).1 (norm_nonneg _) hBs₀)).trans
      (le_max_left _ _)
  · have H := (component_le_row_norm (Matrix.vecMul (S tag z) (N z)) j).trans
      (physicalTip_row_mul_norm_le (S tag z) (N z))
    exact (H.trans (mul_le_mul (hzS hzoff tag) (hzPN hzoff).2 (norm_nonneg _) hBs₀)).trans
      (le_max_right _ _)

end
end Nuttall.DeficitII
