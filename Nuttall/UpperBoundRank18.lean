import Nuttall.UpperBoundRank11To16
import Nuttall.CenteredReplayRank18K3To4Arithmetic
import Nuttall.CenteredReplayRank18K5To6Arithmetic
import Nuttall.CenteredReplayRank18K7To9Arithmetic

namespace Nuttall

theorem replayRank18Fast_checked : centeredSmallRankReplayFast 18 = true := by
  apply centeredSmallRankReplayFast_of_bands
  intro K hlo hhi
  have h : K ≤ 9 := hhi
  by_cases h₁ : K ≤ 4
  · exact rank18K3To4_checked K (Finset.mem_Icc.mpr ⟨hlo,h₁⟩)
  by_cases h₂ : K ≤ 6
  · exact rank18K5To6_checked K (Finset.mem_Icc.mpr ⟨by omega,h₂⟩)
  · exact rank18K7To9_checked K (Finset.mem_Icc.mpr ⟨by omega,h⟩)

theorem signs_two_mul_rank18 : signRegularWronskians (2*18) 18 :=
  signs_of_centered_smallRank_replay_fast (by decide) (by decide) replayRank18Fast_checked

theorem kernelIntegrationOrder_le_two_mul_rank_18 :
    kernelIntegrationOrder 18 ≤ ((2*18:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    signs_two_mul_rank18.strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_rank_18

end Nuttall
