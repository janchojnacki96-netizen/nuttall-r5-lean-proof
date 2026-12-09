import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept223To225 : MiddleSchurFineGroupData :=
  ⟨223,225,179,35,#[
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
    #[⟨14984015022,15017385628,-57195,274288,-58647⟩, ⟨14950865896,14984015025,-40185,228875,-41364⟩, ⟨14917935808,14950865899,-53323,133041,-54139⟩, ⟨14885222358,14917935811,-126364,219787,-127880⟩],
    #[⟨15113241084,15145603129,-102510,74499,-103285⟩, ⟨15081085607,15113241087,-104849,188705,-106135⟩, ⟨15049134506,15081085610,-130865,270477,-132623⟩, ⟨15017385625,15049134509,-130155,352847,-132270⟩],
    #[⟨15238690879,15270103651,-143292,216715,-144869⟩, ⟨15207471178,15238690882,-125503,33903,-126201⟩, ⟨15176442574,15207471181,-110936,51943,-111650⟩, ⟨15145603126,15176442577,-196552,225810,-198402⟩],
    #[⟨15360578943,15391096647,-83974,194087,-85192⟩, ⟨15330242059,15360578946,21560,156612,20968⟩, ⟨15300084212,15330242062,-172420,174812,-173941⟩, ⟨15270103648,15300084215,-287352,393957,-290335⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept223To225_coarse_checked :
    ((List.range' 2 (35-1)).filter (fun j => !(([32,33,34,35] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 223 225 j (schurCoarseCache 223)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept223To225_band32_checked : upperExcept223To225.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept223To225_band33_checked : upperExcept223To225.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept223To225_band34_checked : upperExcept223To225.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept223To225_band35_checked : upperExcept223To225.fastBand 35 = true := by native_decide

#print axioms upperExcept223To225_coarse_checked
#print axioms upperExcept223To225_band32_checked
#print axioms upperExcept223To225_band33_checked
#print axioms upperExcept223To225_band34_checked
#print axioms upperExcept223To225_band35_checked
end Nuttall
