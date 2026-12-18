import Nuttall.DeficitIIFirstModeAugmentedD9Data
import Nuttall.DeficitIIFirstModeNativeSequenceBankFamilyCases
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology Matrix Matrix.Norms.Operator
noncomputable section
set_option autoImplicit false

private theorem continuous_physical_row_mul_one_add :
    Continuous (fun p : D8Row × D8JumpMatrix => d8RowMul p.1 (1+p.2)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro j
  have hr (k : Fin 2) : Continuous (fun p : D8Row × D8JumpMatrix => p.1 k) :=
    ((continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))).comp continuous_fst
  have hm (k : Fin 2) : Continuous (fun p : D8Row × D8JumpMatrix => (1+p.2) k j) :=
    (show Continuous (fun p : D8Row × D8JumpMatrix => (1:D8JumpMatrix)+p.2) from
      continuous_const.add continuous_snd).matrix_elem k j
  exact ((hr 0).mul (hm 0)).add ((hr 1).mul (hm 1)) |>.congr (by
    intro x
    simp [d8RowMul,Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two])

namespace FirstModeAugmentedD9Data

/-- Recover exactly the sequence bank pair emitted by the D9 data.
The plus-side L² property follows from the literal signed jump and
the uniform coefficient bound. Component limits combine without
reselecting traces or probe steps. -/
theorem sequence_bank_pair {G : D10ActualStoppedContour} {q ρ : ℝ} {A : Set ℂ}
    {H : ℂ → D8Row} (D : FirstModeAugmentedD9Data G q ρ A H) (i : FirstModeArc G) :
    FirstModeNativeSequenceBankPair G D.circle D.kind D.κ H i
      (D.Δ i) (D.Hplus i) (D.Hminus i) := by
  let S := (firstModeNativeSource G i).support
  let μ := (volume : Measure ℝ).restrict S
  have hS : MeasurableSet S := (firstModeNativeSource G i).support_measurable
  have hJ : ∀ᵐ s ∂μ, D.Hplus i s = d8RowMul (D.Hminus i s) (1+D.Δ i s) :=
    (ae_restrict_iff' hS).mpr (D.hJump i)
  have hM : AEStronglyMeasurable (D.Hplus i) μ := by
    have hm := continuous_physical_row_mul_one_add.comp_aestronglyMeasurable
      ((D.hFin i).aestronglyMeasurable.prodMk (D.hMeas i))
    exact hm.congr (hJ.mono fun _ hs => hs.symm)
  obtain ⟨B,hB⟩ := D.jump_bound
  let b := max B 0
  let c := Real.sqrt 2*(‖(1:D8JumpMatrix)‖+b)
  have hMajor : MemLp (fun s => c*‖D.Hminus i s‖) 2 μ := by
    have heq : (c • (fun s : ℝ => ‖D.Hminus i s‖)) = (fun s => c*‖D.Hminus i s‖) := by
      funext s
      change c • ‖D.Hminus i s‖ = c*‖D.Hminus i s‖
      exact smul_eq_mul _ _
    rw [← heq]
    exact (D.hFin i).norm.const_smul c
  have hp : MemLp (D.Hplus i) 2 μ := by
    apply hMajor.mono' hM
    filter_upwards [hJ,hB i] with s hJs hBs
    rw [hJs]
    apply d8_row_mul_norm_le_of_bound
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hBs.trans (le_max_left _ _)))
  have hP := ae_all_iff.mpr (D.hPlus i)
  have hN := ae_all_iff.mpr (D.hMinus i)
  refine ⟨hp,D.hFin i,?_⟩
  filter_upwards [hJ,hP,hN] with s hj hp hn
  refine ⟨hj,?_,?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hp)
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hn)

end FirstModeAugmentedD9Data
end
end Nuttall.DeficitII
