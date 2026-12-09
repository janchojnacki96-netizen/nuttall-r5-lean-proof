import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup72To74FastChunkK2To3
import Nuttall.MiddleSchurFineGroup72To74FastChunkK4To5
import Nuttall.MiddleSchurFineGroup72To74FastChunkK6To7
import Nuttall.MiddleSchurFineGroup72To74FastChunkK8To9
import Nuttall.MiddleSchurFineGroup72To74FastChunkK10To11
import Nuttall.MiddleSchurFineGroup72To74FastChunkK12To13
import Nuttall.MiddleSchurFineGroup72To74FastChunkK14To15
import Nuttall.MiddleSchurFineGroup72To74FastChunkK16To17
import Nuttall.MiddleSchurFineGroup72To74FastChunkK18To19

namespace Nuttall

theorem fineGroup72To74FastChunk_checked : fineGroup72To74FastChunk.checkFast = true := by
  apply fineGroup72To74FastChunk.checkFast_of_bands fineGroup72To74FastChunk_header
  intro K hlo hhi
  have H : K ≤ 19 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q16 : K < 16
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK14To15_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q18 : K < 18
  · exact List.all_eq_true.mp fineGroup72To74FastChunkK16To17_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup72To74FastChunkK18To19_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup72To74FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 72 ≤ row.1.lastRank →
      row.1.firstRank ≤ 74 → row.1.cutoffHundredths ≤ fineGroup72To74FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_72_to_74_chunked {r : ℕ}
    (hr : 72 ≤ r) (hr' : r ≤ 74) : signRegularWronskians (2*r) r :=
  fineGroup72To74FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup72To74FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup72To74FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_72_to_74_chunked {r : ℕ}
    (hr : 72 ≤ r) (hr' : r ≤ 74) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_72_to_74_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_72_to_74_chunked

end Nuttall
