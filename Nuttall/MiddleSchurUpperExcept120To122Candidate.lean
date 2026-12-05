import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept120To122 : MiddleSchurFineGroupData :=
  ⟨120,122,162,25,#[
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
    #[⟨12810418623,12866572144,-242913,153050,-244647⟩, ⟨12754993957,12810418626,-226028,183767,-227823⟩, ⟨12700282511,12754993960,-179886,171896,-181427⟩, ⟨12646269119,12700282514,-159591,222487,-161264⟩],
    #[⟨13022777723,13076124303,-56594,158005,-57534⟩, ⟨12970078776,13022777726,-16897,133043,-17554⟩, ⟨12918014461,12970078779,-155850,169393,-157275⟩, ⟨12866572141,12918014464,-384456,213188,-387073⟩],
    #[⟨13225118235,13275926249,-98160,70324,-98898⟩, ⟨13174889134,13225118238,-83501,79039,-84213⟩, ⟨13125228030,13174889137,-119427,171323,-120700⟩, ⟨13076124300,13125228033,-285412,315680,-288044⟩],
    #[⟨13418344150,13466845116,-277787,-41101,-278824⟩, ⟨13370363471,13418344153,-239610,83427,-241025⟩, ⟨13322893839,13370363474,-301019,93712,-302748⟩, ⟨13275926246,13322893842,-303730,162369,-305771⟩],
    #[⟨13603242215,13649637268,-273014,180701,-275001⟩, ⟨13557317062,13603242218,-259605,120764,-261271⟩, ⟨13511853926,13557317065,-302518,9973,-303887⟩, ⟨13466845113,13511853929,-409389,17414,-411258⟩],
    #[⟨13780501403,13824966399,-19150,138961,-19843⟩, ⟨13736462704,13780501406,-45607,174655,-46572⟩, ⟨13692843531,13736462707,-116958,144314,-118102⟩, ⟨13649637265,13692843534,-461473,282160,-464729⟩],
    #[⟨13950728483,13993418080,-25886,130420,-26571⟩, ⟨13908427220,13950728486,-32118,169937,-33003⟩, ⟨13866508434,13908427223,-12759,119305,-13338⟩, ⟨13824966396,13866508437,-144299,272941,-146126⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_coarse_checked :
    ((List.range' 2 (25-1)).filter (fun j => !(([19,20,21,22,23,24,25] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 120 122 j (schurCoarseCache 120)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band19_checked : upperExcept120To122.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band20_checked : upperExcept120To122.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band21_checked : upperExcept120To122.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band22_checked : upperExcept120To122.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band23_checked : upperExcept120To122.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band24_checked : upperExcept120To122.fastBand 24 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept120To122_band25_checked : upperExcept120To122.fastBand 25 = true := by native_decide

#print axioms upperExcept120To122_coarse_checked
#print axioms upperExcept120To122_band19_checked
#print axioms upperExcept120To122_band20_checked
#print axioms upperExcept120To122_band21_checked
#print axioms upperExcept120To122_band22_checked
#print axioms upperExcept120To122_band23_checked
#print axioms upperExcept120To122_band24_checked
#print axioms upperExcept120To122_band25_checked
end Nuttall
