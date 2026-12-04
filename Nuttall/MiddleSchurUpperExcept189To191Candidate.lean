import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept189To191 : MiddleSchurFineGroupData :=
  ⟨189,191,174,32,#[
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
    #[⟨14424300449,14462425467,-158125,152171,-159484⟩, ⟨14386475361,14424300452,-128816,116021,-129888⟩, ⟨14348946290,14386475364,-134668,90790,-135656⟩, ⟨14311709393,14348946293,-228535,220285,-230501⟩],
    #[⟨14571218060,14608031523,-121004,20063,-121622⟩, ⟨14534681524,14571218063,-164920,115151,-166147⟩, ⟨14498418457,14534681527,-195352,185062,-197018⟩, ⟨14462425464,14498418460,-229910,231230,-231930⟩],
    #[⟨14713273389,14748862740,-20259,97950,-20777⟩, ⟨14677940437,14713273392,-127752,139369,-128922⟩, ⟨14642860819,14677940440,-174310,134569,-175663⟩, ⟨14608031520,14642860822,-300973,211506,-303217⟩],
    #[⟨14850778157,14885222361,-21702,162889,-22511⟩, ⟨14816571964,14850778160,-43568,189186,-44588⟩, ⟨14782601053,14816571967,-21862,145087,-22593⟩, ⟨14748862737,14782601056,-169376,281699,-171351⟩],
    #[⟨14984015022,15017385628,-106110,111995,-107065⟩, ⟨14950865896,14984015025,-108310,144025,-109415⟩, ⟨14917935808,14950865899,-111136,173778,-112384⟩, ⟨14885222358,14917935811,-97127,293233,-98837⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept189To191_coarse_checked :
    ((List.range' 2 (32-1)).filter (fun j => !(([28,29,30,31,32] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 189 191 j (schurCoarseCache 189)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept189To191_band28_checked : upperExcept189To191.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept189To191_band29_checked : upperExcept189To191.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept189To191_band30_checked : upperExcept189To191.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept189To191_band31_checked : upperExcept189To191.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept189To191_band32_checked : upperExcept189To191.fastBand 32 = true := by native_decide

#print axioms upperExcept189To191_coarse_checked
#print axioms upperExcept189To191_band28_checked
#print axioms upperExcept189To191_band29_checked
#print axioms upperExcept189To191_band30_checked
#print axioms upperExcept189To191_band31_checked
#print axioms upperExcept189To191_band32_checked
end Nuttall
