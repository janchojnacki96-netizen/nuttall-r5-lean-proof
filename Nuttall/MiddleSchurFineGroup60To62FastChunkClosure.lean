import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup60To62FastChunkK2To3
import Nuttall.MiddleSchurFineGroup60To62FastChunkK4To5
import Nuttall.MiddleSchurFineGroup60To62FastChunkK6To7
import Nuttall.MiddleSchurFineGroup60To62FastChunkK8To9
import Nuttall.MiddleSchurFineGroup60To62FastChunkK10To11
import Nuttall.MiddleSchurFineGroup60To62FastChunkK12To13
import Nuttall.MiddleSchurFineGroup60To62FastChunkK14To15
import Nuttall.MiddleSchurFineGroup60To62FastChunkK16To17

namespace Nuttall

theorem fineGroup60To62FastChunk_checked : fineGroup60To62FastChunk.checkFast = true := by
  apply fineGroup60To62FastChunk.checkFast_of_bands fineGroup60To62FastChunk_header
  intro K hlo hhi
  have H : K ≤ 17 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q16 : K < 16
  · exact List.all_eq_true.mp fineGroup60To62FastChunkK14To15_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup60To62FastChunkK16To17_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup60To62FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 60 ≤ row.1.lastRank →
      row.1.firstRank ≤ 62 → row.1.cutoffHundredths ≤ fineGroup60To62FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_60_to_62_chunked {r : ℕ}
    (hr : 60 ≤ r) (hr' : r ≤ 62) : signRegularWronskians (2*r) r :=
  fineGroup60To62FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup60To62FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup60To62FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_60_to_62_chunked {r : ℕ}
    (hr : 60 ≤ r) (hr' : r ≤ 62) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_60_to_62_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_60_to_62_chunked

end Nuttall
