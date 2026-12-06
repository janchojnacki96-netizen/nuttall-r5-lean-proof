import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept114To116 : MiddleSchurFineGroupData :=
  ⟨114,116,161,25,#[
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
    #[⟨12586995136,12646269122,-280211,261638,-282584⟩, ⟨12528546879,12586995139,-278947,215662,-281113⟩, ⟨12470905354,12528546882,-112453,171596,-113697⟩, ⟨12414052172,12470905357,-239121,241133,-241224⟩],
    #[⟨12810418623,12866572144,-180136,-64534,-180643⟩, ⟨12754993957,12810418626,-219863,3670,-220842⟩, ⟨12700282511,12754993960,-225500,35646,-226644⟩, ⟨12646269119,12700282514,-331590,159887,-333742⟩],
    #[⟨13022777723,13076124303,-237546,217187,-239537⟩, ⟨12970078776,13022777726,-293382,157474,-295356⟩, ⟨12918014461,12970078779,-310420,130715,-312352⟩, ⟨12866572141,12918014464,-375199,72579,-377160⟩],
    #[⟨13225118235,13275926249,-36036,196500,-37055⟩, ⟨13174889134,13225118238,40434,195746,39754⟩, ⟨13125228030,13174889137,-148885,236296,-150572⟩, ⟨13076124300,13125228033,-296388,318794,-299082⟩],
    #[⟨13418344150,13466845116,-2985,188118,-3822⟩, ⟨13370363471,13418344153,-1863,128782,-2436⟩, ⟨13322893839,13370363474,-24632,159607,-25439⟩, ⟨13275926246,13322893842,-258311,373401,-261077⟩],
    #[⟨13603242215,13649637268,-67320,180839,-68407⟩, ⟨13557317062,13603242218,-54315,180849,-55345⟩, ⟨13511853926,13557317065,13247,186812,12487⟩, ⟨13466845113,13511853929,-211282,322231,-213618⟩],
    #[⟨13780501403,13824966399,-39529,9819,-39746⟩, ⟨13736462704,13780501406,-110442,144044,-111557⟩, ⟨13692843531,13736462707,-110768,87796,-111638⟩, ⟨13649637265,13692843534,-228454,253088,-230563⟩],
    #[⟨13950728483,13993418080,-41778,12038,-42014⟩, ⟨13908427220,13950728486,-111557,77176,-112384⟩, ⟨13866508434,13908427223,-109200,63572,-109957⟩, ⟨13824966396,13866508437,-237580,191190,-239458⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_coarse_checked :
    ((List.range' 2 (25-1)).filter (fun j => !(([18,19,20,21,22,23,24,25] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 114 116 j (schurCoarseCache 114)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band18_checked : upperExcept114To116.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band19_checked : upperExcept114To116.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band20_checked : upperExcept114To116.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band21_checked : upperExcept114To116.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band22_checked : upperExcept114To116.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band23_checked : upperExcept114To116.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band24_checked : upperExcept114To116.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept114To116_band25_checked : upperExcept114To116.fastBand 25 = true := by native_decide

#print axioms upperExcept114To116_coarse_checked
#print axioms upperExcept114To116_band18_checked
#print axioms upperExcept114To116_band19_checked
#print axioms upperExcept114To116_band20_checked
#print axioms upperExcept114To116_band21_checked
#print axioms upperExcept114To116_band22_checked
#print axioms upperExcept114To116_band23_checked
#print axioms upperExcept114To116_band24_checked
#print axioms upperExcept114To116_band25_checked
end Nuttall
