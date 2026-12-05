import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept208To210 : MiddleSchurFineGroupData :=
  ⟨208,210,177,34,#[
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
    #[],
    #[],
    #[],
    #[⟨14713273389,14748862740,-285273,125972,-287074⟩, ⟨14677940437,14713273392,-205493,-26846,-206276⟩, ⟨14642860819,14677940440,-193383,-77756,-193890⟩, ⟨14608031520,14642860822,-308009,48266,-309569⟩],
    #[⟨14850778157,14885222361,-170680,181849,-172224⟩, ⟨14816571964,14850778160,-164567,123762,-165830⟩, ⟨14782601053,14816571967,-166627,87209,-167739⟩, ⟨14748862737,14782601056,-472547,168107,-475352⟩],
    #[⟨14984015022,15017385628,-26500,199770,-27491⟩, ⟨14950865896,14984015025,-29347,157101,-30164⟩, ⟨14917935808,14950865899,-32764,183243,-33710⟩, ⟨14885222358,14917935811,-356044,237059,-358641⟩],
    #[⟨15113241084,15145603129,-19077,171578,-19912⟩, ⟨15081085607,15113241087,26313,169239,25687⟩, ⟨15049134506,15081085610,-13772,157848,-14524⟩, ⟨15017385625,15049134509,-84324,259087,-85828⟩],
    #[⟨15238690879,15270103651,-13390,117794,-13965⟩, ⟨15207471178,15238690882,-58331,107323,-59057⟩, ⟨15176442574,15207471181,-76580,179962,-77704⟩, ⟨15145603126,15176442577,-198906,300029,-201091⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept208To210_coarse_checked :
    ((List.range' 2 (34-1)).filter (fun j => !(([30,31,32,33,34] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 208 210 j (schurCoarseCache 208)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept208To210_band30_checked : upperExcept208To210.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept208To210_band31_checked : upperExcept208To210.fastBand 31 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept208To210_band32_checked : upperExcept208To210.fastBand 32 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept208To210_band33_checked : upperExcept208To210.fastBand 33 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept208To210_band34_checked : upperExcept208To210.fastBand 34 = true := by native_decide

#print axioms upperExcept208To210_coarse_checked
#print axioms upperExcept208To210_band30_checked
#print axioms upperExcept208To210_band31_checked
#print axioms upperExcept208To210_band32_checked
#print axioms upperExcept208To210_band33_checked
#print axioms upperExcept208To210_band34_checked
end Nuttall
