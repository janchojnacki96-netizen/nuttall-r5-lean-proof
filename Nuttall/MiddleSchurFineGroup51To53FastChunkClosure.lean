import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup51To53FastChunkK2To3
import Nuttall.MiddleSchurFineGroup51To53FastChunkK4To5
import Nuttall.MiddleSchurFineGroup51To53FastChunkK6To7
import Nuttall.MiddleSchurFineGroup51To53FastChunkK8To9
import Nuttall.MiddleSchurFineGroup51To53FastChunkK10To11
import Nuttall.MiddleSchurFineGroup51To53FastChunkK12To13
import Nuttall.MiddleSchurFineGroup51To53FastChunkK14To15
import Nuttall.MiddleSchurFineGroup51To53FastChunkK16To16

namespace Nuttall

theorem fineGroup51To53FastChunk_checked : fineGroup51To53FastChunk.checkFast = true := by
  apply fineGroup51To53FastChunk.checkFast_of_bands fineGroup51To53FastChunk_header
  intro K hlo hhi
  have H : K ≤ 16 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q16 : K < 16
  · exact List.all_eq_true.mp fineGroup51To53FastChunkK14To15_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup51To53FastChunkK16To16_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup51To53FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 51 ≤ row.1.lastRank →
      row.1.firstRank ≤ 53 → row.1.cutoffHundredths ≤ fineGroup51To53FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_51_to_53_chunked {r : ℕ}
    (hr : 51 ≤ r) (hr' : r ≤ 53) : signRegularWronskians (2*r) r :=
  fineGroup51To53FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup51To53FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup51To53FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_51_to_53_chunked {r : ℕ}
    (hr : 51 ≤ r) (hr' : r ≤ 53) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_51_to_53_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_51_to_53_chunked

end Nuttall
