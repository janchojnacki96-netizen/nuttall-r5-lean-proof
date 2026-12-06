import Nuttall.MiddleSchurFineRank33Replay
import Nuttall.SchurFineSound
import Nuttall.MiddleParityAssembly
import Nuttall.MiddleParityReplayAll
import Nuttall.FiniteScalarBlockCover
import Nuttall.ReverseSignRegularity

namespace Nuttall

private theorem rank33_cutoff_bound :
    ∀ x ∈ middlePreciseSliceCutoffs, x.1.firstRank ≤ 33 → 33 ≤ x.1.lastRank →
      x.1.cutoffHundredths ≤ 128 := by native_decide

/-- All signed Wronskians in rank 33, including the zero-deficit cases. -/
theorem signRegularWronskians_two_mul_rank_33 : signRegularWronskians (2*33) 33 := by
  apply signRegularWronskians_two_mul_of_lowerMiddleSchur (by decide) (by decide)
    middleParityRows_all_checked
  intro row hrow h₁ h₂ u hu hub hno
  by_cases hk : lastActiveTheta u < 2
  · have H := symmetric_margin_of_middle_initial (p:=33) (k:=33) (by decide)
      (by decide) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno H
  let K := lastActiveTheta u
  have hK₀ : 2 ≤ K := by omega
  have hb₀ : u ≤ (128:ℝ)/100 := hub.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast rank33_cutoff_bound row hrow h₁ h₂) (by norm_num))
  have hK₁ : K ≤ 12 := lastActiveTheta_le_cutoff_index hb₀
    (scalarCutoffIndex_bounds (b:=128) (K:=12) (by decide +kernel)).2
  have hC := List.all_eq_true.mp middleSchurFineRank33All_checked K (by
    rw [List.mem_range'_1]
    omega)
  change (schurCoarseCellCheck 33 33 K (schurCoarseCache 33) ||
    (List.range 4).all (fun p => (schurFineRank33ProposedCell K p).mixedCheck 33 33 32 K p 12
      (schurCoarseCache 33))) = true at hC
  rcases Bool.or_eq_true_iff.mp hC with hc | hc
  · exact schur_coarseCell_sound (l:=32) (by decide) (by decide) (by decide) (by decide)
      hK₀ (by omega) hu rfl hno hc
  · obtain ⟨p,hp,hv⟩ := schurV_exists_quarter (schurV_mem_window hK₀ hu (K:=K) rfl)
    exact (schurFineRank33ProposedCell K p).mixed_sound
      (by decide) (by decide) (by decide) (by decide) hK₀ (by omega) hp
      hu rfl hno hv (List.all_eq_true.mp hc p (List.mem_range.mpr hp))

theorem kernelIntegrationOrder_le_66_at_rank_33 : kernelIntegrationOrder 33 ≤ 66 :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signRegularWronskians_two_mul_rank_33.strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_rank_33
#print axioms kernelIntegrationOrder_le_66_at_rank_33

end Nuttall
