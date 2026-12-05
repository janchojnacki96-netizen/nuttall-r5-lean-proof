import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept202To204 : MiddleSchurFineGroupData :=
  ⟨202,204,176,33,#[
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
    #[⟨14713273389,14748862740,-57322,199519,-58447⟩, ⟨14677940437,14713273392,-124502,283710,-126290⟩, ⟨14642860819,14677940440,-131448,273015,-133219⟩, ⟨14608031520,14642860822,-225355,300352,-227657⟩],
    #[⟨14850778157,14885222361,-102204,115235,-103157⟩, ⟨14816571964,14850778160,-16927,85655,-17377⟩, ⟨14782601053,14816571967,-31356,142395,-32117⟩, ⟨14748862737,14782601056,-189132,213111,-190894⟩],
    #[⟨14984015022,15017385628,-103954,119785,-104934⟩, ⟨14950865896,14984015025,-119093,121616,-120147⟩, ⟨14917935808,14950865899,-88913,115288,-89808⟩, ⟨14885222358,14917935811,-199733,189999,-201440⟩],
    #[⟨15113241084,15145603129,-156917,-3771,-157588⟩, ⟨15081085607,15113241087,-226167,55476,-227401⟩, ⟨15049134506,15081085610,-209786,87170,-211087⟩, ⟨15017385625,15049134509,-286487,187150,-288561⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept202To204_coarse_checked :
    ((List.range' 2 (33-1)).filter (fun j => !(([30,31,32,33] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 202 204 j (schurCoarseCache 202)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept202To204_band30_checked : upperExcept202To204.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept202To204_band31_checked : upperExcept202To204.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept202To204_band32_checked : upperExcept202To204.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept202To204_band33_checked : upperExcept202To204.fastBand 33 = true := by native_decide

#print axioms upperExcept202To204_coarse_checked
#print axioms upperExcept202To204_band30_checked
#print axioms upperExcept202To204_band31_checked
#print axioms upperExcept202To204_band32_checked
#print axioms upperExcept202To204_band33_checked
end Nuttall
