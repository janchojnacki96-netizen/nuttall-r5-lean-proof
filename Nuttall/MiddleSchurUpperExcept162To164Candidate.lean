import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept162To164 : MiddleSchurFineGroupData :=
  ⟨162,164,170,29,#[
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
    #[⟨13950728483,13993418080,-111844,246258,-113412⟩, ⟨13908427220,13950728486,-135269,306786,-137205⟩, ⟨13866508434,13908427223,-39536,254891,-40826⟩, ⟨13824966396,13866508437,-92203,263074,-93759⟩],
    #[⟨14114460621,14155511554,-112056,46429,-112750⟩, ⟨14073764775,14114460624,-146558,69620,-147505⟩, ⟨14033418923,14073764778,-144322,71293,-145267⟩, ⟨13993418077,14033418926,-257066,235348,-259222⟩],
    #[⟨14272175637,14311709396,-44144,205320,-45237⟩, ⟨14232967698,14272175640,-106273,82173,-107099⟩, ⟨14194081124,14232967701,-130388,64917,-131244⟩, ⟨14155511551,14194081127,-301484,248228,-303891⟩],
    #[⟨14424300449,14462425467,-211686,175578,-213382⟩, ⟨14386475361,14424300452,-67654,154724,-68628⟩, ⟨14348946290,14386475364,-51580,167456,-52540⟩, ⟨14311709393,14348946293,-239509,282395,-241795⟩],
    #[⟨14571218060,14608031523,-210283,2734,-211216⟩, ⟨14534681524,14571218063,-194857,-13139,-195653⟩, ⟨14498418457,14534681527,-192243,129713,-193653⟩, ⟨14462425464,14498418460,-366564,257590,-369297⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept162To164_coarse_checked :
    ((List.range' 2 (29-1)).filter (fun j => !(([25,26,27,28,29] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 162 164 j (schurCoarseCache 162)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept162To164_band25_checked : upperExcept162To164.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept162To164_band26_checked : upperExcept162To164.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept162To164_band27_checked : upperExcept162To164.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept162To164_band28_checked : upperExcept162To164.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept162To164_band29_checked : upperExcept162To164.fastBand 29 = true := by native_decide

#print axioms upperExcept162To164_coarse_checked
#print axioms upperExcept162To164_band25_checked
#print axioms upperExcept162To164_band26_checked
#print axioms upperExcept162To164_band27_checked
#print axioms upperExcept162To164_band28_checked
#print axioms upperExcept162To164_band29_checked
end Nuttall
