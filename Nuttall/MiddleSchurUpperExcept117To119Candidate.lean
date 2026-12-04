import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept117To119 : MiddleSchurFineGroupData :=
  ⟨117,119,162,25,#[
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
    #[⟨12810418623,12866572144,-59498,237923,-60801⟩, ⟨12754993957,12810418626,-117400,244672,-118986⟩, ⟨12700282511,12754993960,-179452,283238,-181478⟩, ⟨12646269119,12700282514,-410586,458257,-414391⟩],
    #[⟨13022777723,13076124303,-297887,-1536,-299185⟩, ⟨12970078776,13022777726,-182371,11473,-183220⟩, ⟨12918014461,12970078779,-183727,114969,-185035⟩, ⟨12866572141,12918014464,-261405,315861,-263933⟩],
    #[⟨13225118235,13275926249,-318378,118663,-320292⟩, ⟨13174889134,13225118238,-262836,-65894,-263699⟩, ⟨13125228030,13174889137,-247266,-29704,-248219⟩, ⟨13076124300,13125228033,-384718,219009,-387362⟩],
    #[⟨13418344150,13466845116,-118543,203914,-119955⟩, ⟨13370363471,13418344153,-177885,186050,-179479⟩, ⟨13322893839,13370363474,-208944,206364,-210763⟩, ⟨13275926246,13322893842,-413897,296358,-417007⟩],
    #[⟨13603242215,13649637268,13037,129992,12524⟩, ⟨13557317062,13603242218,-24109,179772,-25002⟩, ⟨13511853926,13557317065,-18447,162999,-19242⟩, ⟨13466845113,13511853929,-154104,354186,-156330⟩],
    #[⟨13780501403,13824966399,38653,180033,38033⟩, ⟨13736462704,13780501406,-12584,172946,-13397⟩, ⟨13692843531,13736462707,-4992,192335,-5856⟩, ⟨13649637265,13692843534,-166467,311192,-168559⟩],
    #[⟨13950728483,13993418080,-33295,176385,-34214⟩, ⟨13908427220,13950728486,-75231,167155,-76293⟩, ⟨13866508434,13908427223,22959,176173,22288⟩, ⟨13824966396,13866508437,-60289,292408,-61834⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_coarse_checked :
    ((List.range' 2 (25-1)).filter (fun j => !(([19,20,21,22,23,24,25] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 117 119 j (schurCoarseCache 117)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band19_checked : upperExcept117To119.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band20_checked : upperExcept117To119.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band21_checked : upperExcept117To119.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band22_checked : upperExcept117To119.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band23_checked : upperExcept117To119.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band24_checked : upperExcept117To119.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept117To119_band25_checked : upperExcept117To119.fastBand 25 = true := by native_decide

#print axioms upperExcept117To119_coarse_checked
#print axioms upperExcept117To119_band19_checked
#print axioms upperExcept117To119_band20_checked
#print axioms upperExcept117To119_band21_checked
#print axioms upperExcept117To119_band22_checked
#print axioms upperExcept117To119_band23_checked
#print axioms upperExcept117To119_band24_checked
#print axioms upperExcept117To119_band25_checked
end Nuttall
