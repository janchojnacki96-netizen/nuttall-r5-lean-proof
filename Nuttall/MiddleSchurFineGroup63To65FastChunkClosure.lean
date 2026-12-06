import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup63To65FastChunkK2To3
import Nuttall.MiddleSchurFineGroup63To65FastChunkK4To5
import Nuttall.MiddleSchurFineGroup63To65FastChunkK6To7
import Nuttall.MiddleSchurFineGroup63To65FastChunkK8To9
import Nuttall.MiddleSchurFineGroup63To65FastChunkK10To11
import Nuttall.MiddleSchurFineGroup63To65FastChunkK12To13
import Nuttall.MiddleSchurFineGroup63To65FastChunkK14To15
import Nuttall.MiddleSchurFineGroup63To65FastChunkK16To17
import Nuttall.MiddleSchurFineGroup63To65FastChunkK18To18

namespace Nuttall

theorem fineGroup63To65FastChunk_checked : fineGroup63To65FastChunk.checkFast = true := by
  apply fineGroup63To65FastChunk.checkFast_of_bands fineGroup63To65FastChunk_header
  intro K hlo hhi
  have H : K ≤ 18 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q16 : K < 16
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK14To15_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q18 : K < 18
  · exact List.all_eq_true.mp fineGroup63To65FastChunkK16To17_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup63To65FastChunkK18To18_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup63To65FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 63 ≤ row.1.lastRank →
      row.1.firstRank ≤ 65 → row.1.cutoffHundredths ≤ fineGroup63To65FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_63_to_65_chunked {r : ℕ}
    (hr : 63 ≤ r) (hr' : r ≤ 65) : signRegularWronskians (2*r) r :=
  fineGroup63To65FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup63To65FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup63To65FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_63_to_65_chunked {r : ℕ}
    (hr : 63 ≤ r) (hr' : r ≤ 65) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_63_to_65_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_63_to_65_chunked

end Nuttall
