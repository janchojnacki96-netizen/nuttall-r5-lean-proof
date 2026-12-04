import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept165To167 : MiddleSchurFineGroupData :=
  ⟨165,167,171,30,#[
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
    #[⟨13950728483,13993418080,-56386,216756,-57582⟩, ⟨13908427220,13950728486,-106304,219011,-107729⟩, ⟨13866508434,13908427223,-199674,222941,-201525⟩, ⟨13824966396,13866508437,-311997,293695,-314649⟩],
    #[⟨14114460621,14155511554,-40010,171916,-40938⟩, ⟨14073764775,14114460624,60741,212474,60076⟩, ⟨14033418923,14073764778,-95707,259183,-97261⟩, ⟨13993418077,14033418926,-254432,410611,-257344⟩],
    #[⟨14272175637,14311709396,-69273,55769,-69821⟩, ⟨14232967698,14272175640,-66605,52161,-67125⟩, ⟨14194081124,14232967701,-86903,282392,-88520⟩, ⟨14155511551,14194081127,-149207,366888,-151467⟩],
    #[⟨14424300449,14462425467,-134723,59228,-135573⟩, ⟨14386475361,14424300452,-149649,69974,-150611⟩, ⟨14348946290,14386475364,-127436,55642,-128238⟩, ⟨14311709393,14348946293,-246494,253932,-248686⟩],
    #[⟨14571218060,14608031523,-15405,149777,-16129⟩, ⟨14534681524,14571218063,-146831,201383,-148356⟩, ⟨14498418457,14534681527,-104446,214859,-105845⟩, ⟨14462425464,14498418460,-203213,189249,-204932⟩],
    #[⟨14713273389,14748862740,-181611,78535,-182750⟩, ⟨14677940437,14713273392,-126818,223865,-128354⟩, ⟨14642860819,14677940440,-181886,224032,-183664⟩, ⟨14608031520,14642860822,-106660,239979,-108178⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_coarse_checked :
    ((List.range' 2 (30-1)).filter (fun j => !(([25,26,27,28,29,30] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 165 167 j (schurCoarseCache 165)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_band25_checked : upperExcept165To167.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_band26_checked : upperExcept165To167.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_band27_checked : upperExcept165To167.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_band28_checked : upperExcept165To167.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_band29_checked : upperExcept165To167.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept165To167_band30_checked : upperExcept165To167.fastBand 30 = true := by native_decide

#print axioms upperExcept165To167_coarse_checked
#print axioms upperExcept165To167_band25_checked
#print axioms upperExcept165To167_band26_checked
#print axioms upperExcept165To167_band27_checked
#print axioms upperExcept165To167_band28_checked
#print axioms upperExcept165To167_band29_checked
#print axioms upperExcept165To167_band30_checked
end Nuttall
