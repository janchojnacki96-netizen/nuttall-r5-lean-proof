import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept159To161 : MiddleSchurFineGroupData :=
  ⟨159,161,170,29,#[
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
    #[⟨13780501403,13824966399,-221741,210643,-223635⟩, ⟨13736462704,13780501406,-238602,209778,-240566⟩, ⟨13692843531,13736462707,-14899,158377,-15658⟩, ⟨13649637265,13692843534,-147853,382143,-150174⟩],
    #[⟨13950728483,13993418080,-43951,42352,-44329⟩, ⟨13908427220,13950728486,-180294,69423,-181388⟩, ⟨13866508434,13908427223,-202146,139223,-203641⟩, ⟨13824966396,13866508437,-386413,383504,-389784⟩],
    #[⟨14114460621,14155511554,-94905,157152,-96009⟩, ⟨14073764775,14114460624,-94691,173186,-95864⟩, ⟨14033418923,14073764778,-87663,134489,-88636⟩, ⟨13993418077,14033418926,-216764,247995,-218799⟩],
    #[⟨14272175637,14311709396,-205250,133391,-206733⟩, ⟨14232967698,14272175640,-266389,157649,-268246⟩, ⟨14194081124,14232967701,-163260,123766,-164517⟩, ⟨14155511551,14194081127,-124061,242103,-125665⟩],
    #[⟨14424300449,14462425467,-216252,10835,-217247⟩, ⟨14386475361,14424300452,-221958,70532,-223239⟩, ⟨14348946290,14386475364,-225671,68334,-226959⟩, ⟨14311709393,14348946293,-323779,125736,-325748⟩],
    #[⟨14571218060,14608031523,-88254,19789,-88728⟩, ⟨14534681524,14571218063,-101614,25249,-102170⟩, ⟨14498418457,14534681527,-143029,73431,-143977⟩, ⟨14462425464,14498418460,-253829,199387,-255814⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_coarse_checked :
    ((List.range' 2 (29-1)).filter (fun j => !(([24,25,26,27,28,29] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 159 161 j (schurCoarseCache 159)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_band24_checked : upperExcept159To161.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_band25_checked : upperExcept159To161.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_band26_checked : upperExcept159To161.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_band27_checked : upperExcept159To161.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_band28_checked : upperExcept159To161.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept159To161_band29_checked : upperExcept159To161.fastBand 29 = true := by native_decide

#print axioms upperExcept159To161_coarse_checked
#print axioms upperExcept159To161_band24_checked
#print axioms upperExcept159To161_band25_checked
#print axioms upperExcept159To161_band26_checked
#print axioms upperExcept159To161_band27_checked
#print axioms upperExcept159To161_band28_checked
#print axioms upperExcept159To161_band29_checked
end Nuttall
