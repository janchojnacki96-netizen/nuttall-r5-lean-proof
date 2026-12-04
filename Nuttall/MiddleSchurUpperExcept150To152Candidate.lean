import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept150To152 : MiddleSchurFineGroupData :=
  ⟨150,152,168,28,#[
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
    #[⟨13603242215,13649637268,-245124,23586,-246301⟩, ⟨13557317062,13603242218,-206955,52044,-208089⟩, ⟨13511853926,13557317065,-194043,88558,-195281⟩, ⟨13466845113,13511853929,-410613,276345,-413621⟩],
    #[⟨13780501403,13824966399,-120041,137240,-121168⟩, ⟨13736462704,13780501406,-221980,98397,-223383⟩, ⟨13692843531,13736462707,-283428,79544,-285018⟩, ⟨13649637265,13692843534,-419270,104334,-421563⟩],
    #[⟨13950728483,13993418080,-44079,41113,-44452⟩, ⟨13908427220,13950728486,-95290,157139,-96396⟩, ⟨13866508434,13908427223,-93455,124099,-94408⟩, ⟨13824966396,13866508437,-299073,251441,-301484⟩],
    #[⟨14114460621,14155511554,17686,129109,17198⟩, ⟨14073764775,14114460624,-116525,163195,-117750⟩, ⟨14033418923,14073764778,-117403,172673,-118674⟩, ⟨13993418077,14033418926,-169087,168004,-170563⟩],
    #[⟨14272175637,14311709396,-6217,157161,-6933⟩, ⟨14232967698,14272175640,-13061,168459,-13856⟩, ⟨14194081124,14232967701,-41153,181544,-42129⟩, ⟨14155511551,14194081127,-170881,306139,-172970⟩],
    #[⟨14424300449,14462425467,-121080,167779,-122345⟩, ⟨14386475361,14424300452,-7204,199598,-8110⟩, ⟨14348946290,14386475364,-7947,259227,-9117⟩, ⟨14311709393,14348946293,-143317,321496,-145353⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_coarse_checked :
    ((List.range' 2 (28-1)).filter (fun j => !(([23,24,25,26,27,28] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 150 152 j (schurCoarseCache 150)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_band23_checked : upperExcept150To152.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_band24_checked : upperExcept150To152.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_band25_checked : upperExcept150To152.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_band26_checked : upperExcept150To152.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_band27_checked : upperExcept150To152.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept150To152_band28_checked : upperExcept150To152.fastBand 28 = true := by native_decide

#print axioms upperExcept150To152_coarse_checked
#print axioms upperExcept150To152_band23_checked
#print axioms upperExcept150To152_band24_checked
#print axioms upperExcept150To152_band25_checked
#print axioms upperExcept150To152_band26_checked
#print axioms upperExcept150To152_band27_checked
#print axioms upperExcept150To152_band28_checked
end Nuttall
