import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept195To197 : MiddleSchurFineGroupData :=
  ⟨195,197,175,33,#[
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
    #[⟨14571218060,14608031523,-166730,86437,-167839⟩, ⟨14534681524,14571218063,-188375,153644,-189873⟩, ⟨14498418457,14534681527,-202149,164143,-203753⟩, ⟨14462425464,14498418460,-170525,178765,-172055⟩],
    #[⟨14713273389,14748862740,-162542,107576,-163725⟩, ⟨14677940437,14713273392,-156525,11379,-157261⟩, ⟨14642860819,14677940440,-176622,69761,-177701⟩, ⟨14608031520,14642860822,-241437,160257,-243196⟩],
    #[⟨14850778157,14885222361,-103938,113558,-104891⟩, ⟨14816571964,14850778160,-119284,148423,-120457⟩, ⟨14782601053,14816571967,-173444,148001,-174852⟩, ⟨14748862737,14782601056,-283045,295906,-285580⟩],
    #[⟨14984015022,15017385628,-81360,-10770,-81670⟩, ⟨14950865896,14984015025,-165912,47957,-166849⟩, ⟨14917935808,14950865899,-171541,57880,-172546⟩, ⟨14885222358,14917935811,-196986,213759,-198785⟩],
    #[⟨15113241084,15145603129,-96511,115575,-97440⟩, ⟨15081085607,15113241087,-111398,85859,-112262⟩, ⟨15049134506,15081085610,-128907,57808,-129725⟩, ⟨15017385625,15049134509,-242999,171021,-244812⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept195To197_coarse_checked :
    ((List.range' 2 (33-1)).filter (fun j => !(([29,30,31,32,33] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 195 197 j (schurCoarseCache 195)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept195To197_band29_checked : upperExcept195To197.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept195To197_band30_checked : upperExcept195To197.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept195To197_band31_checked : upperExcept195To197.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept195To197_band32_checked : upperExcept195To197.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept195To197_band33_checked : upperExcept195To197.fastBand 33 = true := by native_decide

#print axioms upperExcept195To197_coarse_checked
#print axioms upperExcept195To197_band29_checked
#print axioms upperExcept195To197_band30_checked
#print axioms upperExcept195To197_band31_checked
#print axioms upperExcept195To197_band32_checked
#print axioms upperExcept195To197_band33_checked
end Nuttall
