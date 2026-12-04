import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept226To228 : MiddleSchurFineGroupData :=
  ⟨226,228,179,35,#[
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
    #[⟨15113241084,15145603129,-159419,246732,-161198⟩, ⟨15081085607,15113241087,-141322,268120,-143115⟩, ⟨15049134506,15081085610,-141331,152155,-142616⟩, ⟨15017385625,15049134509,-213164,216124,-215044⟩],
    #[⟨15238690879,15270103651,-31115,165383,-31976⟩, ⟨15207471178,15238690882,-30077,140641,-30825⟩, ⟨15176442574,15207471181,37702,191648,37027⟩, ⟨15145603126,15176442577,-193081,384339,-195610⟩],
    #[⟨15360578943,15391096647,-169774,53995,-170754⟩, ⟨15330242059,15360578946,-183027,155419,-184509⟩, ⟨15300084212,15330242062,-211368,111492,-212782⟩, ⟨15270103648,15300084215,-193102,231724,-194963⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept226To228_coarse_checked :
    ((List.range' 2 (35-1)).filter (fun j => !(([33,34,35] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 226 228 j (schurCoarseCache 226)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept226To228_band33_checked : upperExcept226To228.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept226To228_band34_checked : upperExcept226To228.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept226To228_band35_checked : upperExcept226To228.fastBand 35 = true := by native_decide

#print axioms upperExcept226To228_coarse_checked
#print axioms upperExcept226To228_band33_checked
#print axioms upperExcept226To228_band34_checked
#print axioms upperExcept226To228_band35_checked
end Nuttall
