import Nuttall.FiniteScalarRowReplay
import Nuttall.FiniteScalarRankCertificates
import Nuttall.FiniteScalarInitialCells
import Nuttall.FiniteSliceUpperBound
import Nuttall.ReverseSignRegularity

namespace Nuttall

private theorem preprintScalarRankBlocks_cutoffs :
    preprintScalarRankBlocks.map (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) =
      (preprintFiniteSliceCutoffs.take 99).map
        (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) := by decide +kernel

private def CentralWronskians (r : ℕ) (u : ℝ) : Prop :=
  (∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → k < 2*r-p →
    0 < shiftedMomentWronskian (2*r-p) k u) ∧
  (∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r →
    (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) → 0 < shiftedMomentWronskian (2*r-p) k u)

private theorem preprintScalarRankBlock_coverage {r : ℕ} (hlo : 1450 ≤ r) (hhi : r < 16405453) :
    ∃ row ∈ preprintScalarRankBlocks, row.firstRank ≤ r ∧ r ≤ row.lastRank ∧
      ∀ u > 0, u ≤ row.cutoff → CentralWronskians r u := by
  refine scalarBlockCover_of_check preprintScalarRankBlocks_checked ?_ ?_ hlo hhi
  · intro s hs u hu hK
    refine ⟨?_, ?_⟩
    · intro p k hk hkp hpr hL
      exact shiftedMomentWronskian_pos_at_knots_of_lastActiveTheta_le_two
        (by omega) hk hkp hpr hL hu (by omega)
    · intro p k hk hkp hpr hoff
      exact shiftedMomentWronskian_pos_of_lastActiveTheta_le_two
        (by omega) hk hkp hpr hu (by omega) hoff
  · intro row hrow s hs u hu hub hKlo hKhi
    have hcheck := List.all_eq_true.mp preprintScalarRankCertificates_checked row hrow
    have hmargin {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ s) :=
      row.symmetric_margin_of_check hcheck hs hk hkp hpr hu hub hKlo hKhi
    refine ⟨?_, ?_⟩
    · intro p k hk hkp hpr hL
      exact shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
        (hmargin hk hkp hpr)
    · intro p k hk hkp hpr hoff
      exact shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hoff
        (hmargin hk hkp hpr)

/-- Theorem 4.1 on the full range of the scalar certificates. -/
theorem signRegularWronskians_two_mul_of_scalarRankBlocks {r : ℕ}
    (hlo : 1450 ≤ r) (hhi : r < 16405453) : signRegularWronskians (2*r) r := by
  obtain ⟨row, hrow, hr, hrS, hcentral⟩ := preprintScalarRankBlock_coverage hlo hhi
  have hkey : (row.firstRank, row.lastRank, row.cutoffHundredths) ∈
      (preprintFiniteSliceCutoffs.take 99).map
        (fun candidate => (candidate.firstRank, candidate.lastRank, candidate.cutoffHundredths)) := by
    rw [← preprintScalarRankBlocks_cutoffs]
    exact List.mem_map_of_mem hrow
  obtain ⟨tail, htail, heq⟩ := List.mem_map.mp hkey
  have hB : tail.cutoff = row.cutoff := by
    simp only [FiniteSliceCutoff.cutoff, ScalarRankBlock.cutoff]
    have hb : tail.cutoffHundredths = row.cutoffHundredths :=
      congrArg (fun (p : ℕ × ℕ × ℕ) => p.2.2) heq
    rw [hb]
  have hS : tail.lastRank = row.lastRank :=
    congrArg (fun (p : ℕ × ℕ × ℕ) => p.2.1) heq
  have hchecked := preprintFiniteSliceCutoff_checked (List.mem_of_mem_take htail)
  refine signRegularWronskians_two_mul_of_finiteSlice tail hchecked (by omega)
    (hS ▸ hrS) ?_ ?_
  · intro p k hk hkp hpr hL u hu hub
    exact (hcentral u hu (hB ▸ hub)).1 p k hk hkp hpr hL
  · intro p k hk hkp hpr u hu hub hoff
    exact (hcentral u hu (hB ▸ hub)).2 p k hk hkp hpr hoff

theorem kernelIntegrationOrder_le_two_mul_of_scalarRankBlocks {r : ℕ}
    (hlo : 1450 ≤ r) (hhi : r < 16405453) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_scalarRankBlocks hlo hhi).strictReverseSignRegular.reverseSignRegular

#print axioms signRegularWronskians_two_mul_of_scalarRankBlocks
#print axioms kernelIntegrationOrder_le_two_mul_of_scalarRankBlocks

end Nuttall
