import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept214To216 : MiddleSchurFineGroupData :=
  ⟨214,216,178,35,#[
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
    #[⟨14850778157,14885222361,-74160,164974,-75207⟩, ⟨14816571964,14850778160,-14458,182232,-15320⟩, ⟨14782601053,14816571967,-41681,194798,-42717⟩, ⟨14748862737,14782601056,-243506,276214,-245782⟩],
    #[⟨14984015022,15017385628,-176664,-52168,-177210⟩, ⟨14950865896,14984015025,-240873,188210,-242752⟩, ⟨14917935808,14950865899,-286563,209690,-288736⟩, ⟨14885222358,14917935811,-259524,349466,-262191⟩],
    #[⟨15113241084,15145603129,-247259,4287,-248361⟩, ⟨15081085607,15113241087,-194346,-5478,-195173⟩, ⟨15049134506,15081085610,-195912,-1879,-196762⟩, ⟨15017385625,15049134509,-359198,109156,-361249⟩],
    #[⟨15238690879,15270103651,-177442,120215,-178746⟩, ⟨15207471178,15238690882,-158702,119337,-159920⟩, ⟨15176442574,15207471181,-198652,46040,-199724⟩, ⟨15145603126,15176442577,-297453,76011,-299089⟩],
    #[⟨15360578943,15391096647,-8888,185716,-9741⟩, ⟨15330242059,15360578946,-58153,107451,-58879⟩, ⟨15300084212,15330242062,-43682,138467,-44480⟩, ⟨15270103648,15300084215,-219956,223469,-221898⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept214To216_coarse_checked :
    ((List.range' 2 (35-1)).filter (fun j => !(([31,32,33,34,35] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 214 216 j (schurCoarseCache 214)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept214To216_band31_checked : upperExcept214To216.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept214To216_band32_checked : upperExcept214To216.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept214To216_band33_checked : upperExcept214To216.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept214To216_band34_checked : upperExcept214To216.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept214To216_band35_checked : upperExcept214To216.fastBand 35 = true := by native_decide

#print axioms upperExcept214To216_coarse_checked
#print axioms upperExcept214To216_band31_checked
#print axioms upperExcept214To216_band32_checked
#print axioms upperExcept214To216_band33_checked
#print axioms upperExcept214To216_band34_checked
#print axioms upperExcept214To216_band35_checked
end Nuttall
