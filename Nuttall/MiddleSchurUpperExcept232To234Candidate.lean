import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept232To234 : MiddleSchurFineGroupData :=
  ⟨232,234,180,36,#[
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
    #[⟨15238690879,15270103651,-215473,128479,-216979⟩, ⟨15207471178,15238690882,-215774,130959,-217293⟩, ⟨15176442574,15207471181,-197438,106326,-198768⟩, ⟨15145603126,15176442577,-276139,177587,-278126⟩],
    #[⟨15360578943,15391096647,-154846,102193,-155972⟩, ⟨15330242059,15360578946,-113592,16404,-114162⟩, ⟨15300084212,15330242062,-82137,80357,-82849⟩, ⟨15270103648,15300084215,-250306,208358,-252315⟩],
    #[⟨15479102028,15508774345,-23925,137251,-24631⟩, ⟨15449599377,15479102031,-27004,116097,-27631⟩, ⟨15420264779,15449599380,-119115,111132,-120124⟩, ⟨15391096644,15420264782,-287739,165774,-289725⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept232To234_coarse_checked :
    ((List.range' 2 (36-1)).filter (fun j => !(([34,35,36] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 232 234 j (schurCoarseCache 232)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept232To234_band34_checked : upperExcept232To234.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept232To234_band35_checked : upperExcept232To234.fastBand 35 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept232To234_band36_checked : upperExcept232To234.fastBand 36 = true := by native_decide

#print axioms upperExcept232To234_coarse_checked
#print axioms upperExcept232To234_band34_checked
#print axioms upperExcept232To234_band35_checked
#print axioms upperExcept232To234_band36_checked
end Nuttall
