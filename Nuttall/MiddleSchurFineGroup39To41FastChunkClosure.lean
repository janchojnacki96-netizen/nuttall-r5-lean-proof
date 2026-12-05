import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup39To41FastChunkK2To3
import Nuttall.MiddleSchurFineGroup39To41FastChunkK4To5
import Nuttall.MiddleSchurFineGroup39To41FastChunkK6To7
import Nuttall.MiddleSchurFineGroup39To41FastChunkK8To9
import Nuttall.MiddleSchurFineGroup39To41FastChunkK10To11
import Nuttall.MiddleSchurFineGroup39To41FastChunkK12To13
import Nuttall.MiddleSchurFineGroup39To41FastChunkK14To14

namespace Nuttall

theorem fineGroup39To41FastChunk_checked : fineGroup39To41FastChunk.checkFast = true := by
  apply fineGroup39To41FastChunk.checkFast_of_bands fineGroup39To41FastChunk_header
  intro K hlo hhi
  have H : K ≤ 14 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup39To41FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup39To41FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup39To41FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup39To41FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup39To41FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup39To41FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup39To41FastChunkK14To14_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup39To41FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 39 ≤ row.1.lastRank →
      row.1.firstRank ≤ 41 → row.1.cutoffHundredths ≤ fineGroup39To41FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_39_to_41_chunked {r : ℕ}
    (hr : 39 ≤ r) (hr' : r ≤ 41) : signRegularWronskians (2*r) r :=
  fineGroup39To41FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup39To41FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup39To41FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_39_to_41_chunked {r : ℕ}
    (hr : 39 ≤ r) (hr' : r ≤ 41) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_39_to_41_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_39_to_41_chunked

end Nuttall
