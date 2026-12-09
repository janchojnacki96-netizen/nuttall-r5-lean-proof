import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept129To131 : MiddleSchurFineGroupData :=
  ⟨129,131,164,26,#[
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
    #[⟨13022777723,13076124303,-223678,191906,-225498⟩, ⟨12970078776,13022777726,-172644,114368,-173901⟩, ⟨12918014461,12970078779,-224801,73702,-226108⟩, ⟨12866572141,12918014464,-311031,213703,-313329⟩],
    #[⟨13225118235,13275926249,-75547,140306,-76493⟩, ⟨13174889134,13225118238,-110300,166589,-111513⟩, ⟨13125228030,13174889137,-108817,165066,-110017⟩, ⟨13076124300,13125228033,-318099,323105,-320907⟩],
    #[⟨13418344150,13466845116,-25073,203121,-26073⟩, ⟨13370363471,13418344153,-46785,233424,-48012⟩, ⟨13322893839,13370363474,-110079,265759,-111725⟩, ⟨13275926246,13322893842,-249923,363863,-252611⟩],
    #[⟨13603242215,13649637268,-61137,30000,-61537⟩, ⟨13557317062,13603242218,-107709,104318,-108638⟩, ⟨13511853926,13557317065,-166704,216730,-168383⟩, ⟨13466845113,13511853929,-158150,391977,-160559⟩],
    #[⟨13780501403,13824966399,-47261,81199,-47824⟩, ⟨13736462704,13780501406,-42329,88652,-42903⟩, ⟨13692843531,13736462707,-125778,103928,-126784⟩, ⟨13649637265,13692843534,-210173,199776,-211968⟩],
    #[⟨13950728483,13993418080,-45389,186366,-46404⟩, ⟨13908427220,13950728486,-47742,112568,-48444⟩, ⟨13866508434,13908427223,-71510,132558,-72404⟩, ⟨13824966396,13866508437,-131890,187055,-133287⟩],
    #[⟨14114460621,14155511554,-168722,186828,-170279⟩, ⟨14073764775,14114460624,-61999,134659,-62861⟩, ⟨14033418923,14073764778,1450,171147,707⟩, ⟨13993418077,14033418926,-161245,375749,-163597⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_coarse_checked :
    ((List.range' 2 (26-1)).filter (fun j => !(([20,21,22,23,24,25,26] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 129 131 j (schurCoarseCache 129)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band20_checked : upperExcept129To131.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band21_checked : upperExcept129To131.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band22_checked : upperExcept129To131.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band23_checked : upperExcept129To131.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band24_checked : upperExcept129To131.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band25_checked : upperExcept129To131.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept129To131_band26_checked : upperExcept129To131.fastBand 26 = true := by native_decide

#print axioms upperExcept129To131_coarse_checked
#print axioms upperExcept129To131_band20_checked
#print axioms upperExcept129To131_band21_checked
#print axioms upperExcept129To131_band22_checked
#print axioms upperExcept129To131_band23_checked
#print axioms upperExcept129To131_band24_checked
#print axioms upperExcept129To131_band25_checked
#print axioms upperExcept129To131_band26_checked
end Nuttall
