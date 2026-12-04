import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup75To77FastChunkK2To3
import Nuttall.MiddleSchurFineGroup75To77FastChunkK4To5
import Nuttall.MiddleSchurFineGroup75To77FastChunkK6To7
import Nuttall.MiddleSchurFineGroup75To77FastChunkK8To9
import Nuttall.MiddleSchurFineGroup75To77FastChunkK10To11
import Nuttall.MiddleSchurFineGroup75To77FastChunkK12To13
import Nuttall.MiddleSchurFineGroup75To77FastChunkK14To15
import Nuttall.MiddleSchurFineGroup75To77FastChunkK16To17
import Nuttall.MiddleSchurFineGroup75To77FastChunkK18To19
import Nuttall.MiddleSchurFineGroup75To77FastChunkK20To20

namespace Nuttall

theorem fineGroup75To77FastChunk_checked : fineGroup75To77FastChunk.checkFast = true := by
  apply fineGroup75To77FastChunk.checkFast_of_bands fineGroup75To77FastChunk_header
  intro K hlo hhi
  have H : K ≤ 20 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q16 : K < 16
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK14To15_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q18 : K < 18
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK16To17_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q20 : K < 20
  · exact List.all_eq_true.mp fineGroup75To77FastChunkK18To19_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup75To77FastChunkK20To20_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup75To77FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 75 ≤ row.1.lastRank →
      row.1.firstRank ≤ 77 → row.1.cutoffHundredths ≤ fineGroup75To77FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_75_to_77_chunked {r : ℕ}
    (hr : 75 ≤ r) (hr' : r ≤ 77) : signRegularWronskians (2*r) r :=
  fineGroup75To77FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup75To77FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup75To77FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_75_to_77_chunked {r : ℕ}
    (hr : 75 ≤ r) (hr' : r ≤ 77) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_75_to_77_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_75_to_77_chunked

end Nuttall
