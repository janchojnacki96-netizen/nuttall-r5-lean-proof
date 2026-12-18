import Nuttall.DeficitINativeCirclePhysicalNormal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Finite exceptional angles pull back to null sets on each
actual Fin 24 circle cell. The two cell endpoints are removed
separately; the original angular origin and all good points
are unchanged. -/
namespace Nuttall.DeficitI.CauchyLensEndpointAssemblyData

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Exact angular coordinate of a native circle cell, excluding
the final 2π representative by using the original half-open turn. -/
theorem cell_parameter_mem_angular_turn
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24) {s : ℝ}
    (hs : s∈Ico 0 (E.cellLen i)) :
    cauchyLensCircleCut E.α E.β i.val+s/E.ρ∈Ico 0 (2*Real.pi) := by
  apply E.angles.cell_subset i
  change cauchyLensCircleCut E.α E.β i.val≤cauchyLensCircleCut E.α E.β i.val+s/E.ρ ∧
    cauchyLensCircleCut E.α E.β i.val+s/E.ρ<cauchyLensCircleCut E.α E.β (i.val+1)
  rw [cauchyLensCircleCut_step]
  refine ⟨le_add_of_nonneg_right (div_nonneg hs.1 E.ρ_pos.le),add_lt_add_of_le_of_lt (le_refl _) ?_⟩
  exact (div_lt_iff₀ E.ρ_pos).2 (by simpa only [cellLen,cauchyLensCircleCellLen,mul_comm] using hs.2)

/-- No unspecified sector crossing or absolute-continuity
axiom is needed. An affine coordinate of positive scale is
injective, so it pulls back finitely many exceptions to
finitely many actual unit-speed cell parameters. -/
theorem cell_parameter_regular_angles_ae
    (E : CauchyLensEndpointAssemblyData) (i : Fin 24)
    (bad : Set ℝ) (hBad : bad.Finite) :
    let θ (s : ℝ) := cauchyLensCircleCut E.α E.β i.val+s/E.ρ
    ∀ᵐ s ∂volume.restrict (E.support (.inl i)),
      s∈Ioo 0 (E.cellLen i) ∧ θ s∈Ico (0:ℝ) (2*Real.pi) \ bad := by
  intro θ
  have hInj : Function.Injective θ := by
    intro s t hst
    change cauchyLensCircleCut E.α E.β i.val+s/E.ρ=
      cauchyLensCircleCut E.α E.β i.val+t/E.ρ at hst
    exact (div_left_inj' E.ρ_pos.ne').1 (add_left_cancel hst)
  have hOff : (θ ⁻¹' bad).Finite := Set.Finite.preimage hInj.injOn hBad
  let μ := volume.restrict (E.support (.inl i))
  have hSupp : MeasurableSet (E.support (.inl i)) := measurableSet_Icc
  have hAE := ae_restrict_mem (μ:=volume) hSupp
  filter_upwards [hAE,hOff.countable.ae_notMem μ,
    (Set.countable_singleton (0:ℝ)).ae_notMem μ,(Set.countable_singleton (E.cellLen i)).ae_notMem μ]
    with s hs hθ h0 hL
  have hcc : s∈Icc 0 (E.cellLen i) := hs
  have h0' : s≠0 := fun H => h0 (mem_singleton_iff.2 H)
  have hL' : s≠E.cellLen i := fun H => hL (mem_singleton_iff.2 H)
  have hoo : s∈Ioo 0 (E.cellLen i) :=
    ⟨lt_of_le_of_ne hcc.1 (Ne.symm h0'),lt_of_le_of_ne hcc.2 hL'⟩
  exact ⟨hoo,E.cell_parameter_mem_angular_turn i ⟨hoo.1.le,hoo.2⟩,hθ⟩

end

end Nuttall.DeficitI.CauchyLensEndpointAssemblyData

#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cell_parameter_mem_angular_turn
#print axioms Nuttall.DeficitI.CauchyLensEndpointAssemblyData.cell_parameter_regular_angles_ae
