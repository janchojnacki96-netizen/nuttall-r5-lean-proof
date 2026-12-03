import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup45To47FastChunkK2To3
import Nuttall.MiddleSchurFineGroup45To47FastChunkK4To5
import Nuttall.MiddleSchurFineGroup45To47FastChunkK6To7
import Nuttall.MiddleSchurFineGroup45To47FastChunkK8To9
import Nuttall.MiddleSchurFineGroup45To47FastChunkK10To11
import Nuttall.MiddleSchurFineGroup45To47FastChunkK12To13
import Nuttall.MiddleSchurFineGroup45To47FastChunkK14To15

namespace Nuttall

theorem fineGroup45To47FastChunk_checked : fineGroup45To47FastChunk.checkFast = true := by
  apply fineGroup45To47FastChunk.checkFast_of_bands fineGroup45To47FastChunk_header
  intro K hlo hhi
  have H : K ≤ 15 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup45To47FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup45To47FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup45To47FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup45To47FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup45To47FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup45To47FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup45To47FastChunkK14To15_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup45To47FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 45 ≤ row.1.lastRank →
      row.1.firstRank ≤ 47 → row.1.cutoffHundredths ≤ fineGroup45To47FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_45_to_47_chunked {r : ℕ}
    (hr : 45 ≤ r) (hr' : r ≤ 47) : signRegularWronskians (2*r) r :=
  fineGroup45To47FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup45To47FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup45To47FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_45_to_47_chunked {r : ℕ}
    (hr : 45 ≤ r) (hr' : r ≤ 47) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_45_to_47_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_45_to_47_chunked

end Nuttall
