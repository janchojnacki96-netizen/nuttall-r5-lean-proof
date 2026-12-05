import Nuttall.MiddleSchurFineGroupFastClosure
import Nuttall.MiddleSchurFineGroup66To68FastChunkK2To3
import Nuttall.MiddleSchurFineGroup66To68FastChunkK4To5
import Nuttall.MiddleSchurFineGroup66To68FastChunkK6To7
import Nuttall.MiddleSchurFineGroup66To68FastChunkK8To9
import Nuttall.MiddleSchurFineGroup66To68FastChunkK10To11
import Nuttall.MiddleSchurFineGroup66To68FastChunkK12To13
import Nuttall.MiddleSchurFineGroup66To68FastChunkK14To15
import Nuttall.MiddleSchurFineGroup66To68FastChunkK16To17
import Nuttall.MiddleSchurFineGroup66To68FastChunkK18To18

namespace Nuttall

theorem fineGroup66To68FastChunk_checked : fineGroup66To68FastChunk.checkFast = true := by
  apply fineGroup66To68FastChunk.checkFast_of_bands fineGroup66To68FastChunk_header
  intro K hlo hhi
  have H : K ≤ 18 := hhi
  by_cases q4 : K < 4
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK2To3_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q6 : K < 6
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK4To5_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q8 : K < 8
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK6To7_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q10 : K < 10
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK8To9_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q12 : K < 12
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK10To11_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q14 : K < 14
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK12To13_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q16 : K < 16
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK14To15_checked K (by
        rw [List.mem_range'_1]
        omega)
  by_cases q18 : K < 18
  · exact List.all_eq_true.mp fineGroup66To68FastChunkK16To17_checked K (by
        rw [List.mem_range'_1]
        omega)
  exact List.all_eq_true.mp fineGroup66To68FastChunkK18To18_checked K (by
      rw [List.mem_range'_1]
      omega)

private theorem fineGroup66To68FastChunk_cutoff_checked :
    ∀ row ∈ middlePreciseSliceCutoffs, 66 ≤ row.1.lastRank →
      row.1.firstRank ≤ 68 → row.1.cutoffHundredths ≤ fineGroup66To68FastChunk.cutoffHundredths := by
  native_decide

theorem signRegularWronskians_two_mul_of_rank_66_to_68_chunked {r : ℕ}
    (hr : 66 ≤ r) (hr' : r ≤ 68) : signRegularWronskians (2*r) r :=
  fineGroup66To68FastChunk.signRegularFast (by omega) (by omega) hr hr' fineGroup66To68FastChunk_checked
    (fun row hrow h₁ h₂ => fineGroup66To68FastChunk_cutoff_checked row hrow (hr.trans h₂) (h₁.trans hr'))

theorem kernelIntegrationOrder_le_two_mul_of_rank_66_to_68_chunked {r : ℕ}
    (hr : 66 ≤ r) (hr' : r ≤ 68) : kernelIntegrationOrder r ≤ ((2*r:ℕ):ℕ∞) :=
  kernelIntegrationOrder_le_of_reverseSignRegular
    (signRegularWronskians_two_mul_of_rank_66_to_68_chunked hr hr').strictReverseSignRegular.reverseSignRegular

#print axioms kernelIntegrationOrder_le_two_mul_of_rank_66_to_68_chunked

end Nuttall
