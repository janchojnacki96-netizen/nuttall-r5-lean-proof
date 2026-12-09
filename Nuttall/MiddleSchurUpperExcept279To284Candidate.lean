import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept279To284 : MiddleSchurFineGroupData :=
  ⟨279,284,185,40,#[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[⟨15816220597,15843616616,-79995,138842,-80954⟩, ⟨15788966207,15816220600,-108842,195844,-110177⟩, ⟨15761852227,15788966210,-109778,164870,-110981⟩, ⟨15734877456,15761852230,-166424,260772,-168295⟩],
    #[⟨15922957538,15949670579,-135399,197488,-136857⟩, ⟨15896378270,15922957541,-176038,179912,-177597⟩, ⟨15869931662,15896378273,-180042,173948,-181592⟩, ⟨15843616613,15869931665,-190542,261774,-192523⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept279To284_coarse_checked :
    ((List.range' 2 (40-1)).filter (fun j => !(([39,40] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 279 284 j (schurCoarseCache 279)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept279To284_band39_checked : upperExcept279To284.fastBand 39 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept279To284_band40_checked : upperExcept279To284.fastBand 40 = true := by native_decide

#print axioms upperExcept279To284_coarse_checked
#print axioms upperExcept279To284_band39_checked
#print axioms upperExcept279To284_band40_checked
end Nuttall
