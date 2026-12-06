import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept238To240 : MiddleSchurFineGroupData :=
  ⟨238,240,180,36,#[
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
    #[⟨15238690879,15270103651,-123916,97138,-124884⟩, ⟨15207471178,15238690882,-96856,107759,-97752⟩, ⟨15176442574,15207471181,-123001,168740,-124279⟩, ⟨15145603126,15176442577,-231433,332658,-233903⟩],
    #[⟨15360578943,15391096647,-147336,72973,-148301⟩, ⟨15330242059,15360578946,-143885,84623,-144886⟩, ⟨15300084212,15330242062,-167878,162064,-169323⟩, ⟨15270103648,15300084215,-301157,247304,-303559⟩],
    #[⟨15479102028,15508774345,-202023,76266,-203242⟩, ⟨15449599377,15479102031,-194113,13000,-195020⟩, ⟨15420264779,15449599380,-170553,44428,-171495⟩, ⟨15391096644,15420264782,-247530,144264,-249246⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept238To240_coarse_checked :
    ((List.range' 2 (36-1)).filter (fun j => !(([34,35,36] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 238 240 j (schurCoarseCache 238)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept238To240_band34_checked : upperExcept238To240.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept238To240_band35_checked : upperExcept238To240.fastBand 35 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept238To240_band36_checked : upperExcept238To240.fastBand 36 = true := by native_decide

#print axioms upperExcept238To240_coarse_checked
#print axioms upperExcept238To240_band34_checked
#print axioms upperExcept238To240_band35_checked
#print axioms upperExcept238To240_band36_checked
end Nuttall
