import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept177To179 : MiddleSchurFineGroupData :=
  ⟨177,179,173,31,#[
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
    #[],
    #[],
    #[⟨14272175637,14311709396,-106454,144699,-107554⟩, ⟨14232967698,14272175640,-112041,184254,-113339⟩, ⟨14194081124,14232967701,-111321,197322,-112673⟩, ⟨14155511551,14194081127,-273074,382369,-275944⟩],
    #[⟨14424300449,14462425467,-253104,134570,-254802⟩, ⟨14386475361,14424300452,-211223,126715,-212703⟩, ⟨14348946290,14386475364,-69900,121599,-70739⟩, ⟨14311709393,14348946293,-132243,268926,-134000⟩],
    #[⟨14571218060,14608031523,-190866,-16879,-191628⟩, ⟨14534681524,14571218063,-202344,-51626,-203004⟩, ⟨14498418457,14534681527,-255242,16691,-256433⟩, ⟨14462425464,14498418460,-331757,324819,-334632⟩],
    #[⟨14713273389,14748862740,-171897,14730,-172715⟩, ⟨14677940437,14713273392,-155062,-51792,-155515⟩, ⟨14642860819,14677940440,-160308,-6564,-160982⟩, ⟨14608031520,14642860822,-262498,125670,-264198⟩],
    #[⟨14850778157,14885222361,-96716,154289,-97815⟩, ⟨14816571964,14850778160,-159179,157475,-160566⟩, ⟨14782601053,14816571967,-210594,102720,-211966⟩, ⟨14748862737,14782601056,-360226,203060,-362693⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept177To179_coarse_checked :
    ((List.range' 2 (31-1)).filter (fun j => !(([27,28,29,30,31] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 177 179 j (schurCoarseCache 177)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept177To179_band27_checked : upperExcept177To179.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept177To179_band28_checked : upperExcept177To179.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept177To179_band29_checked : upperExcept177To179.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept177To179_band30_checked : upperExcept177To179.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept177To179_band31_checked : upperExcept177To179.fastBand 31 = true := by native_decide

#print axioms upperExcept177To179_coarse_checked
#print axioms upperExcept177To179_band27_checked
#print axioms upperExcept177To179_band28_checked
#print axioms upperExcept177To179_band29_checked
#print axioms upperExcept177To179_band30_checked
#print axioms upperExcept177To179_band31_checked
end Nuttall
