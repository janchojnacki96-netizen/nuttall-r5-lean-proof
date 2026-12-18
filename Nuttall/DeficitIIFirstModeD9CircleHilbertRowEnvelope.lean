import Nuttall.DeficitIIFirstModeAmbientCircleBanks
import Nuttall.DeficitIPhysicalTipHRowNorm

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation HomogeneousRow
open LowerEndpointGraph CurvedRoot LensCommonCollar Airy Airy.Saddle OuterReflection
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem c161_row_coordinate_bound
    (S : Fin 2 → ℂ) (N : Mat) (k : Fin 2) :
    ‖(S ᵥ* N) k‖ ≤ (‖S 0‖+‖S 1‖)*‖N‖ := by

  have hrow : ‖Matrix.replicateRow (Fin 1) (S ᵥ* N)‖ =
      ∑ j : Fin 2, ‖(S ᵥ* N) j‖ :=
    Matrix.linfty_opNorm_replicateRow (ι := Fin 1) (S ᵥ* N)
  have he := hrow.symm.trans_le (physicalTip_row_mul_norm_le S N)

  exact (Finset.single_le_sum
    (fun j _ => norm_nonneg ((S ᵥ* N) j))
    (Finset.mem_univ k)).trans he

/-- Ambient local factor bounds at a point of the actual endpoint
circle control the whole stopped Hilbert row, with its exact tag
selector and both inverses. No continuity of the selector is needed. -/
theorem firstMode_stopped_circle_norm_envelope_of_local_factor_caps
    (stop : D10ActualStoppedContour)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (tip : Bool) (z₀ : ℂ)
    (hOther : (stop.E (!tip)).ρ < ‖z₀-(stop.E (!tip)).chart.tip‖) :
    let φ := fun z => phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    let PU := firstModeUpperCircleValue (q:ℝ) ρ a b d χ (stop.F true) φ
    let P := fun z => if tip then PU z else lowerParametrixReflection PU z
    let S := fun tag z => firstModeLensRow tag q p a b u h R lam d ε χ c ell z
    let N := firstModeOuterModelInv a b d χ
    (∀ tag : Option Bool, ∃ B≥0, ∀ᶠ z in 𝓝 z₀,
      z ∉ range (physicalMomentPoint a b χ) → ‖S tag z 0‖+‖S tag z 1‖ ≤ B) →
    (∃ D≥0, ∀ᶠ z in 𝓝 z₀, z ∉ range (physicalMomentPoint a b χ) →
      ‖(P z)⁻¹‖≤D ∧ ‖N z‖≤D) →
    ∃ B≥0, ∀ᶠ z in 𝓝 z₀, z∉range (physicalMomentPoint a b χ) →
      ‖firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z‖≤B := by
  intro φ PU P S N hRow hInv
  obtain ⟨D,hD,hDb⟩ := hInv
  have hc (j : Fin 2) : ∃ B≥0, ∀ᶠ z in 𝓝 z₀,
      z∉range (physicalMomentPoint a b χ) →
      ‖(firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j‖≤B := by
    apply firstMode_stopped_H_ambient_circle_of_fixed_bank_caps
      stop q p a b u h R lam d ε ρ χ c ell tip z₀ j hOther
    intro tag
    obtain ⟨B,hB,hA⟩ := hRow tag
    refine ⟨B*D,?_⟩
    filter_upwards [hA,hDb] with z hA' hDb'
    intro hz
    refine ⟨?_,?_⟩
    · exact (c161_row_coordinate_bound (S tag z) ((P z)⁻¹) j).trans
        (mul_le_mul (hA' hz) (hDb' hz).1 (norm_nonneg _) hB)
    · exact (c161_row_coordinate_bound (S tag z) (N z) j).trans
        (mul_le_mul (hA' hz) (hDb' hz).2 (norm_nonneg _) hB)
  obtain ⟨B₀,h₀,hB₀⟩ := hc 0
  obtain ⟨B₁,h₁,hB₁⟩ := hc 1
  refine ⟨B₀+B₁,add_nonneg h₀ h₁,?_⟩
  filter_upwards [hB₀,hB₁] with z hz₀ hz₁ hz
  let v := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z
  have hk₀ := pow_le_pow_left₀ (norm_nonneg (v.ofLp 0)) (hz₀ hz) 2
  have hk₁ := pow_le_pow_left₀ (norm_nonneg (v.ofLp 1)) (hz₁ hz) 2
  have hsq : ‖v.ofLp 0‖^2+‖v.ofLp 1‖^2 ≤ (B₀+B₁)^2 := by
    nlinarith only [hk₀,hk₁,mul_nonneg h₀ h₁]
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (add_nonneg h₀ h₁)] at h
  change ‖v‖≤B₀+B₁
  rw [PiLp.norm_eq_of_L2,Fin.sum_univ_two]
  exact h

end
end Nuttall.DeficitII
