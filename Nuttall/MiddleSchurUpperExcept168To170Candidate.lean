import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept168To170 : MiddleSchurFineGroupData :=
  ⟨168,170,171,30,#[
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
    #[⟨13950728483,13993418080,-260107,101045,-261689⟩, ⟨13908427220,13950728486,-217648,-69253,-218298⟩, ⟨13866508434,13908427223,-245877,-24706,-246846⟩, ⟨13824966396,13866508437,-373882,87579,-375903⟩],
    #[⟨14114460621,14155511554,-37846,92312,-38416⟩, ⟨14073764775,14114460624,-106380,138105,-107451⟩, ⟨14033418923,14073764778,-295620,143198,-297542⟩, ⟨13993418077,14033418926,-349258,198893,-351658⟩],
    #[⟨14272175637,14311709396,-4491,250044,-5606⟩, ⟨14232967698,14272175640,-86921,288830,-88567⟩, ⟨14194081124,14232967701,-53789,288808,-55289⟩, ⟨14155511551,14194081127,-223819,214903,-225740⟩],
    #[⟨14424300449,14462425467,-21615,180252,-22499⟩, ⟨14386475361,14424300452,-43171,199476,-44234⟩, ⟨14348946290,14386475364,-40287,191963,-41304⟩, ⟨14311709393,14348946293,-169992,393063,-172458⟩],
    #[⟨14571218060,14608031523,-163356,101659,-164517⟩, ⟨14534681524,14571218063,-132716,102266,-133745⟩, ⟨14498418457,14534681527,-83551,109837,-84398⟩, ⟨14462425464,14498418460,-176462,244662,-178306⟩],
    #[⟨14713273389,14748862740,-175933,180120,-177492⟩, ⟨14677940437,14713273392,-122745,169501,-124025⟩, ⟨14642860819,14677940440,-135482,31534,-136214⟩, ⟨14608031520,14642860822,-230646,170812,-232404⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_coarse_checked :
    ((List.range' 2 (30-1)).filter (fun j => !(([25,26,27,28,29,30] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 168 170 j (schurCoarseCache 168)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_band25_checked : upperExcept168To170.fastBand 25 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_band26_checked : upperExcept168To170.fastBand 26 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_band27_checked : upperExcept168To170.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_band28_checked : upperExcept168To170.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_band29_checked : upperExcept168To170.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept168To170_band30_checked : upperExcept168To170.fastBand 30 = true := by native_decide

#print axioms upperExcept168To170_coarse_checked
#print axioms upperExcept168To170_band25_checked
#print axioms upperExcept168To170_band26_checked
#print axioms upperExcept168To170_band27_checked
#print axioms upperExcept168To170_band28_checked
#print axioms upperExcept168To170_band29_checked
#print axioms upperExcept168To170_band30_checked
end Nuttall
