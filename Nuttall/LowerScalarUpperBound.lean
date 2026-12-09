import Nuttall.FiniteAnalyticUpperBound

namespace Nuttall

private def lowerScalarRankBlocks : List ScalarRankBlock := [
  ⟨1312,1344,226,2,91⟩,
  ⟨1345,1396,227,91,93⟩,
  ⟨1397,1449,228,93,95⟩
]

private def lowerScalarSliceCutoffs : List FiniteSliceCutoff := [
  ⟨1312,1344,226,8153650⟩,
  ⟨1345,1396,227,8197800⟩,
  ⟨1397,1449,228,8241756⟩
]

private theorem lowerScalarRankBlocks_checked :
    checkScalarBlockCover 1312 1450 2 lowerScalarRankBlocks = true := by decide +kernel

private theorem lowerScalarRankCertificates_checked :
    lowerScalarRankBlocks.all ScalarRankBlock.checkCertificate = true := by native_decide

private theorem lowerScalarSliceCutoffs_checked :
    lowerScalarSliceCutoffs.all checkFiniteSliceCutoff = true := by decide +kernel

private theorem lowerScalarRankBlocks_cutoffs :
    lowerScalarRankBlocks.map (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) =
      lowerScalarSliceCutoffs.map (fun row => (row.firstRank, row.lastRank, row.cutoffHundredths)) := by decide

/-- Three extra scalar blocks verify the signs at level 2r from 1312
to the start of the preprint's high-rank scalar range. -/
theorem signRegularWronskians_two_mul_of_lowerScalarRankBlocks {r : ℕ}
    (hlo : 1312 ≤ r) (hhi : r < 1450) : signRegularWronskians (2*r) r :=
  signRegularWronskians_two_mul_of_checkedScalarBlocks (by decide) lowerScalarRankBlocks_checked
    lowerScalarRankCertificates_checked lowerScalarRankBlocks_cutoffs
    (List.all_eq_true.mp lowerScalarSliceCutoffs_checked) hlo hhi

theorem signRegularWronskians_two_mul_of_rank_ge_1312 {r : ℕ}
    (hr : 1312 ≤ r) : signRegularWronskians (2*r) r := by
  by_cases h : r < 1450
  · exact signRegularWronskians_two_mul_of_lowerScalarRankBlocks hr h
  · exact signRegularWronskians_two_mul_of_rank_ge_1450 (le_of_not_gt h)

theorem kernelIntegrationOrder_le_two_mul_of_rank_ge_1312 {r : ℕ}
    (hr : 1312 ≤ r) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_ge_1312 hr).strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_ge_1312

end Nuttall
