import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept235To237 : MiddleSchurFineGroupData :=
  ⟨235,237,180,36,#[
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
    #[⟨15238690879,15270103651,-246437,77495,-247856⟩, ⟨15207471178,15238690882,-150274,66921,-151225⟩, ⟨15176442574,15207471181,-186358,114385,-187675⟩, ⟨15145603126,15176442577,-209158,142235,-210697⟩],
    #[⟨15360578943,15391096647,-137986,77458,-138930⟩, ⟨15330242059,15360578946,-190423,37065,-191420⟩, ⟨15300084212,15330242062,-203405,37384,-204460⟩, ⟨15270103648,15300084215,-319146,133801,-321130⟩],
    #[⟨15479102028,15508774345,-131197,29747,-131902⟩, ⟨15449599377,15479102031,-170863,110073,-172094⟩, ⟨15420264779,15449599380,-167555,90194,-168684⟩, ⟨15391096644,15420264782,-201276,217736,-203111⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept235To237_coarse_checked :
    ((List.range' 2 (36-1)).filter (fun j => !(([34,35,36] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 235 237 j (schurCoarseCache 235)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept235To237_band34_checked : upperExcept235To237.fastBand 34 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept235To237_band35_checked : upperExcept235To237.fastBand 35 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept235To237_band36_checked : upperExcept235To237.fastBand 36 = true := by native_decide

#print axioms upperExcept235To237_coarse_checked
#print axioms upperExcept235To237_band34_checked
#print axioms upperExcept235To237_band35_checked
#print axioms upperExcept235To237_band36_checked
end Nuttall
