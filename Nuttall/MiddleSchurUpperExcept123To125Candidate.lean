import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept123To125 : MiddleSchurFineGroupData :=
  ⟨123,125,163,26,#[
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
    #[⟨13022777723,13076124303,-123694,151626,-124900⟩, ⟨12970078776,13022777726,-164404,269403,-166304⟩, ⟨12918014461,12970078779,-211408,232452,-213352⟩, ⟨12866572141,12918014464,-204141,469875,-207093⟩],
    #[⟨13225118235,13275926249,-15556,102252,-16072⟩, ⟨13174889134,13225118238,-148233,149888,-149539⟩, ⟨13125228030,13174889137,-153106,205037,-154675⟩, ⟨13076124300,13125228033,-310838,246842,-313280⟩],
    #[⟨13418344150,13466845116,-51318,132228,-52122⟩, ⟨13370363471,13418344153,-45327,124555,-46071⟩, ⟨13322893839,13370363474,-73956,153230,-74951⟩, ⟨13275926246,13322893842,-184524,307158,-186677⟩],
    #[⟨13603242215,13649637268,-260086,148099,-261874⟩, ⟨13557317062,13603242218,-257379,93498,-258916⟩, ⟨13511853926,13557317065,-137487,115013,-138593⟩, ⟨13466845113,13511853929,-141646,219752,-143229⟩],
    #[⟨13780501403,13824966399,-269300,-7881,-270445⟩, ⟨13736462704,13780501406,-290310,-73290,-291261⟩, ⟨13692843531,13736462707,-286496,40456,-287928⟩, ⟨13649637265,13692843534,-335132,243226,-337665⟩],
    #[⟨13950728483,13993418080,-212992,144227,-214557⟩, ⟨13908427220,13950728486,-231180,153085,-232863⟩, ⟨13866508434,13908427223,-307956,71308,-309617⟩, ⟨13824966396,13866508437,-477335,201834,-480309⟩],
    #[⟨14114460621,14155511554,-19732,115526,-20325⟩, ⟨14073764775,14114460624,-43786,130292,-44549⟩, ⟨14033418923,14073764778,-38415,114413,-39085⟩, ⟨13993418077,14033418926,-171774,247991,-173612⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_coarse_checked :
    ((List.range' 2 (26-1)).filter (fun j => !(([20,21,22,23,24,25,26] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 123 125 j (schurCoarseCache 123)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band20_checked : upperExcept123To125.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band21_checked : upperExcept123To125.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band22_checked : upperExcept123To125.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band23_checked : upperExcept123To125.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band24_checked : upperExcept123To125.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band25_checked : upperExcept123To125.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept123To125_band26_checked : upperExcept123To125.fastBand 26 = true := by native_decide

#print axioms upperExcept123To125_coarse_checked
#print axioms upperExcept123To125_band20_checked
#print axioms upperExcept123To125_band21_checked
#print axioms upperExcept123To125_band22_checked
#print axioms upperExcept123To125_band23_checked
#print axioms upperExcept123To125_band24_checked
#print axioms upperExcept123To125_band25_checked
#print axioms upperExcept123To125_band26_checked
end Nuttall
