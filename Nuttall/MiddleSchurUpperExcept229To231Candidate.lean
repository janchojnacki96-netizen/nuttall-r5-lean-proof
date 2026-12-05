import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept229To231 : MiddleSchurFineGroupData :=
  ⟨229,231,179,35,#[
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
    #[⟨15113241084,15145603129,-151442,165741,-152831⟩, ⟨15081085607,15113241087,-137849,109653,-138933⟩, ⟨15049134506,15081085610,-158052,52130,-158973⟩, ⟨15017385625,15049134509,-187443,127633,-188823⟩],
    #[⟨15238690879,15270103651,-134068,149762,-135311⟩, ⟨15207471178,15238690882,-147681,143214,-148955⟩, ⟨15176442574,15207471181,-174481,123940,-175788⟩, ⟨15145603126,15176442577,-229666,238750,-231717⟩],
    #[⟨15360578943,15391096647,13431,167238,12757⟩, ⟨15330242059,15360578946,-12562,180567,-13408⟩, ⟨15300084212,15330242062,-42746,173906,-43695⟩, ⟨15270103648,15300084215,-156624,318245,-158704⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept229To231_coarse_checked :
    ((List.range' 2 (35-1)).filter (fun j => !(([33,34,35] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 229 231 j (schurCoarseCache 229)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept229To231_band33_checked : upperExcept229To231.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept229To231_band34_checked : upperExcept229To231.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept229To231_band35_checked : upperExcept229To231.fastBand 35 = true := by native_decide

#print axioms upperExcept229To231_coarse_checked
#print axioms upperExcept229To231_band33_checked
#print axioms upperExcept229To231_band34_checked
#print axioms upperExcept229To231_band35_checked
end Nuttall
