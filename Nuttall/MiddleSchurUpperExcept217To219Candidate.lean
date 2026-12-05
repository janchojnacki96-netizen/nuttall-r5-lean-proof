import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept217To219 : MiddleSchurFineGroupData :=
  ⟨217,219,178,35,#[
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
    #[⟨14984015022,15017385628,-98654,229502,-100091⟩, ⟨14950865896,14984015025,-62154,229602,-63432⟩, ⟨14917935808,14950865899,-54993,129173,-55800⟩, ⟨14885222358,14917935811,-287087,322334,-289756⟩],
    #[⟨15113241084,15145603129,-173179,136677,-174536⟩, ⟨15081085607,15113241087,-178849,143432,-180261⟩, ⟨15049134506,15081085610,-96960,229070,-98388⟩, ⟨15017385625,15049134509,-116555,255434,-118184⟩],
    #[⟨15238690879,15270103651,-201550,-1856,-202425⟩, ⟨15207471178,15238690882,-169540,-30955,-170147⟩, ⟨15176442574,15207471181,-172759,20925,-173608⟩, ⟨15145603126,15176442577,-353009,247112,-355637⟩],
    #[⟨15360578943,15391096647,-245846,8251,-246959⟩, ⟨15330242059,15360578946,-246277,7655,-247389⟩, ⟨15300084212,15330242062,-237531,1384,-238578⟩, ⟨15270103648,15300084215,-273143,57236,-274590⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept217To219_coarse_checked :
    ((List.range' 2 (35-1)).filter (fun j => !(([32,33,34,35] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 217 219 j (schurCoarseCache 217)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept217To219_band32_checked : upperExcept217To219.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept217To219_band33_checked : upperExcept217To219.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept217To219_band34_checked : upperExcept217To219.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept217To219_band35_checked : upperExcept217To219.fastBand 35 = true := by native_decide

#print axioms upperExcept217To219_coarse_checked
#print axioms upperExcept217To219_band32_checked
#print axioms upperExcept217To219_band33_checked
#print axioms upperExcept217To219_band34_checked
#print axioms upperExcept217To219_band35_checked
end Nuttall
