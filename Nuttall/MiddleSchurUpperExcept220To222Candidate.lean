import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept220To222 : MiddleSchurFineGroupData :=
  ⟨220,222,178,35,#[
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
    #[⟨14984015022,15017385628,-201843,98440,-203158⟩, ⟨14950865896,14984015025,-193035,197918,-194747⟩, ⟨14917935808,14950865899,-195922,217059,-197731⟩, ⟨14885222358,14917935811,-209863,275059,-211987⟩],
    #[⟨15113241084,15145603129,-126767,179283,-128107⟩, ⟨15081085607,15113241087,-132163,177027,-133517⟩, ⟨15049134506,15081085610,-123612,133155,-124737⟩, ⟨15017385625,15049134509,-328386,242323,-330885⟩],
    #[⟨15238690879,15270103651,-94762,213114,-96110⟩, ⟨15207471178,15238690882,-92354,229261,-93763⟩, ⟨15176442574,15207471181,-89000,256565,-90513⟩, ⟨15145603126,15176442577,-242029,309303,-244443⟩],
    #[⟨15360578943,15391096647,-218458,59402,-219675⟩, ⟨15330242059,15360578946,-65238,-8093,-65489⟩, ⟨15300084212,15330242062,-110642,77463,-111466⟩, ⟨15270103648,15300084215,-189844,160200,-191377⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept220To222_coarse_checked :
    ((List.range' 2 (35-1)).filter (fun j => !(([32,33,34,35] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 220 222 j (schurCoarseCache 220)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept220To222_band32_checked : upperExcept220To222.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept220To222_band33_checked : upperExcept220To222.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept220To222_band34_checked : upperExcept220To222.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept220To222_band35_checked : upperExcept220To222.fastBand 35 = true := by native_decide

#print axioms upperExcept220To222_coarse_checked
#print axioms upperExcept220To222_band32_checked
#print axioms upperExcept220To222_band33_checked
#print axioms upperExcept220To222_band34_checked
#print axioms upperExcept220To222_band35_checked
end Nuttall
