import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept201To201 : MiddleSchurFineGroupData :=
  ⟨201,201,176,33,#[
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
    #[⟨14571218060,14608031523,8514,219141,7591⟩, ⟨14534681524,14571218063,111648,213600,111201⟩, ⟨14498418457,14534681527,47012,149726,46562⟩, ⟨14462425464,14498418460,9722,344110,8257⟩],
    #[⟨14713273389,14748862740,-77635,87361,-78358⟩, ⟨14677940437,14713273392,64762,149011,64393⟩, ⟨14642860819,14677940440,-108282,148172,-109405⟩, ⟨14608031520,14642860822,-138125,203502,-139621⟩],
    #[⟨14850778157,14885222361,-54307,107248,-55015⟩, ⟨14816571964,14850778160,-52530,-4120,-52742⟩, ⟨14782601053,14816571967,-50387,44805,-50804⟩, ⟨14748862737,14782601056,-150489,112526,-151641⟩],
    #[⟨14984015022,15017385628,-185185,-100065,-185558⟩, ⟨14950865896,14984015025,-145737,-59563,-146115⟩, ⟨14917935808,14950865899,-166562,-48571,-167079⟩, ⟨14885222358,14917935811,-57120,260091,-58509⟩],
    #[⟨15113241084,15145603129,26984,60911,26835⟩, ⟨15081085607,15113241087,-47032,56622,-47486⟩, ⟨15049134506,15081085610,-31938,85346,-32452⟩, ⟨15017385625,15049134509,-231150,24988,-232272⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept201To201_coarse_checked :
    ((List.range' 2 (33-1)).filter (fun j => !(([29,30,31,32,33] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 201 201 j (schurCoarseCache 201)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept201To201_band29_checked : upperExcept201To201.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept201To201_band30_checked : upperExcept201To201.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept201To201_band31_checked : upperExcept201To201.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept201To201_band32_checked : upperExcept201To201.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept201To201_band33_checked : upperExcept201To201.fastBand 33 = true := by native_decide

#print axioms upperExcept201To201_coarse_checked
#print axioms upperExcept201To201_band29_checked
#print axioms upperExcept201To201_band30_checked
#print axioms upperExcept201To201_band31_checked
#print axioms upperExcept201To201_band32_checked
#print axioms upperExcept201To201_band33_checked
end Nuttall
