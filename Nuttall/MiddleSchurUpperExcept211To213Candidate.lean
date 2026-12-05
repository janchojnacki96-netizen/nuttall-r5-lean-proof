import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept211To213 : MiddleSchurFineGroupData :=
  ⟨211,213,177,34,#[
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
    #[⟨14850778157,14885222361,-290033,58581,-291560⟩, ⟨14816571964,14850778160,-299836,38575,-301318⟩, ⟨14782601053,14816571967,-290721,54389,-292232⟩, ⟨14748862737,14782601056,-267920,181842,-269890⟩],
    #[⟨14984015022,15017385628,-139303,-4083,-139896⟩, ⟨14950865896,14984015025,-158166,-19453,-158774⟩, ⟨14917935808,14950865899,-181039,12427,-181887⟩, ⟨14885222358,14917935811,-305300,187635,-307459⟩],
    #[⟨15113241084,15145603129,-22071,139703,-22780⟩, ⟨15081085607,15113241087,-92788,109824,-93676⟩, ⟨15049134506,15081085610,-208023,159761,-209634⟩, ⟨15017385625,15049134509,-279070,179242,-281077⟩],
    #[⟨15238690879,15270103651,-49611,215222,-50771⟩, ⟨15207471178,15238690882,-39481,211644,-40581⟩, ⟨15176442574,15207471181,12337,159098,11694⟩, ⟨15145603126,15176442577,-105003,259607,-106600⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept211To213_coarse_checked :
    ((List.range' 2 (34-1)).filter (fun j => !(([31,32,33,34] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 211 213 j (schurCoarseCache 211)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept211To213_band31_checked : upperExcept211To213.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept211To213_band32_checked : upperExcept211To213.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept211To213_band33_checked : upperExcept211To213.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept211To213_band34_checked : upperExcept211To213.fastBand 34 = true := by native_decide

#print axioms upperExcept211To213_coarse_checked
#print axioms upperExcept211To213_band31_checked
#print axioms upperExcept211To213_band32_checked
#print axioms upperExcept211To213_band33_checked
#print axioms upperExcept211To213_band34_checked
end Nuttall
