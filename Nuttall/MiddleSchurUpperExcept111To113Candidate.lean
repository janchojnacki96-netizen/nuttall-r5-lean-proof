import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept111To113 : MiddleSchurFineGroupData :=
  ⟨111,113,160,24,#[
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
    #[⟨12586995136,12646269122,-201262,4560,-202164⟩, ⟨12528546879,12586995139,-293190,-3707,-294458⟩, ⟨12470905354,12528546882,-316517,52758,-318134⟩, ⟨12414052172,12470905357,-513205,375172,-517095⟩],
    #[⟨12810418623,12866572144,-125246,298032,-127100⟩, ⟨12754993957,12810418626,-138440,279189,-140269⟩, ⟨12700282511,12754993960,-291742,159008,-293716⟩, ⟨12646269119,12700282514,-439583,245120,-442581⟩],
    #[⟨13022777723,13076124303,-67958,213782,-69192⟩, ⟨12970078776,13022777726,-38076,185285,-39054⟩, ⟨12918014461,12970078779,17557,264437,16476⟩, ⟨12866572141,12918014464,-113357,394048,-115579⟩],
    #[⟨13225118235,13275926249,-28765,201945,-29776⟩, ⟨13174889134,13225118238,12670,169133,11984⟩, ⟨13125228030,13174889137,-287,126812,-844⟩, ⟨13076124300,13125228033,-263047,379514,-265861⟩],
    #[⟨13418344150,13466845116,-101326,166435,-102499⟩, ⟨13370363471,13418344153,-139529,178872,-140924⟩, ⟨13322893839,13370363474,-65084,158315,-66063⟩, ⟨13275926246,13322893842,-136706,365695,-138906⟩],
    #[⟨13603242215,13649637268,-61279,9004,-61587⟩, ⟨13557317062,13603242218,-131601,55885,-132422⟩, ⟨13511853926,13557317065,-110808,58972,-111552⟩, ⟨13466845113,13511853929,-237130,229414,-239173⟩],
    #[⟨13780501403,13824966399,-173896,588,-174660⟩, ⟨13736462704,13780501406,-175128,73507,-176217⟩, ⟨13692843531,13736462707,-144068,70806,-145009⟩, ⟨13649637265,13692843534,-240169,194433,-242072⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_coarse_checked :
    ((List.range' 2 (24-1)).filter (fun j => !(([18,19,20,21,22,23,24] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 111 113 j (schurCoarseCache 111)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band18_checked : upperExcept111To113.fastBand 18 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band19_checked : upperExcept111To113.fastBand 19 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band20_checked : upperExcept111To113.fastBand 20 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band21_checked : upperExcept111To113.fastBand 21 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band22_checked : upperExcept111To113.fastBand 22 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band23_checked : upperExcept111To113.fastBand 23 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept111To113_band24_checked : upperExcept111To113.fastBand 24 = true := by native_decide

#print axioms upperExcept111To113_coarse_checked
#print axioms upperExcept111To113_band18_checked
#print axioms upperExcept111To113_band19_checked
#print axioms upperExcept111To113_band20_checked
#print axioms upperExcept111To113_band21_checked
#print axioms upperExcept111To113_band22_checked
#print axioms upperExcept111To113_band23_checked
#print axioms upperExcept111To113_band24_checked
end Nuttall
