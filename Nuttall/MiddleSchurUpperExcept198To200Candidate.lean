import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept198To200 : MiddleSchurFineGroupData :=
  ⟨198,200,176,33,#[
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
    #[⟨14571218060,14608031523,-134742,149990,-135989⟩, ⟨14534681524,14571218063,-133453,169073,-134778⟩, ⟨14498418457,14534681527,-106201,181225,-107460⟩, ⟨14462425464,14498418460,-216595,369618,-219162⟩],
    #[⟨14713273389,14748862740,-112818,79943,-113662⟩, ⟨14677940437,14713273392,-74176,36309,-74660⟩, ⟨14642860819,14677940440,-146689,175330,-148099⟩, ⟨14608031520,14642860822,-247098,322068,-249590⟩],
    #[⟨14850778157,14885222361,-250860,77640,-252299⟩, ⟨14816571964,14850778160,-198708,67313,-199873⟩, ⟨14782601053,14816571967,-177274,35946,-178208⟩, ⟨14748862737,14782601056,-240677,158053,-242423⟩],
    #[⟨14984015022,15017385628,-131333,132188,-132487⟩, ⟨14950865896,14984015025,-159550,134191,-160837⟩, ⟨14917935808,14950865899,-172878,86088,-174012⟩, ⟨14885222358,14917935811,-320409,107395,-322283⟩],
    #[⟨15113241084,15145603129,-95007,18199,-95503⟩, ⟨15081085607,15113241087,-128896,74448,-129787⟩, ⟨15049134506,15081085610,-108096,81794,-108928⟩, ⟨15017385625,15049134509,-263690,220265,-265809⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept198To200_coarse_checked :
    ((List.range' 2 (33-1)).filter (fun j => !(([29,30,31,32,33] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 198 200 j (schurCoarseCache 198)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept198To200_band29_checked : upperExcept198To200.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept198To200_band30_checked : upperExcept198To200.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept198To200_band31_checked : upperExcept198To200.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept198To200_band32_checked : upperExcept198To200.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept198To200_band33_checked : upperExcept198To200.fastBand 33 = true := by native_decide

#print axioms upperExcept198To200_coarse_checked
#print axioms upperExcept198To200_band29_checked
#print axioms upperExcept198To200_band30_checked
#print axioms upperExcept198To200_band31_checked
#print axioms upperExcept198To200_band32_checked
#print axioms upperExcept198To200_band33_checked
end Nuttall
