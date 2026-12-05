import Nuttall.MiddleSchurFastBand
namespace Nuttall

def upperExcept180To182 : MiddleSchurFineGroupData :=
  ⟨180,182,173,31,#[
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
    #[⟨14272175637,14311709396,-153703,199405,-155250⟩, ⟨14232967698,14272175640,-108184,248439,-109746⟩, ⟨14194081124,14232967701,-138231,266107,-140002⟩, ⟨14155511551,14194081127,-185425,291180,-187512⟩],
    #[⟨14424300449,14462425467,-40663,82476,-41203⟩, ⟨14386475361,14424300452,-56121,109929,-56849⟩, ⟨14348946290,14386475364,-55632,112146,-56367⟩, ⟨14311709393,14348946293,-264955,228853,-267118⟩],
    #[⟨14571218060,14608031523,-96509,154904,-97610⟩, ⟨14534681524,14571218063,-71096,219940,-72371⟩, ⟨14498418457,14534681527,-77283,217502,-78574⟩, ⟨14462425464,14498418460,-149911,205183,-151466⟩],
    #[⟨14713273389,14748862740,-148031,-62820,-148405⟩, ⟨14677940437,14713273392,-198936,114241,-200308⟩, ⟨14642860819,14677940440,-270092,156646,-271961⟩, ⟨14608031520,14642860822,-287952,233101,-290234⟩],
    #[⟨14850778157,14885222361,-165319,-18822,-165961⟩, ⟨14816571964,14850778160,-213913,-18582,-214769⟩, ⟨14782601053,14816571967,-187631,-23643,-188349⟩, ⟨14748862737,14782601056,-316835,98142,-318652⟩]
  ]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept180To182_coarse_checked :
    ((List.range' 2 (31-1)).filter (fun j => !(([27,28,29,30,31] : List ℕ).contains j))).all
      (fun j => schurCoarseCellCheck 180 182 j (schurCoarseCache 180)) = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept180To182_band27_checked : upperExcept180To182.fastBand 27 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept180To182_band28_checked : upperExcept180To182.fastBand 28 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept180To182_band29_checked : upperExcept180To182.fastBand 29 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept180To182_band30_checked : upperExcept180To182.fastBand 30 = true := by native_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperExcept180To182_band31_checked : upperExcept180To182.fastBand 31 = true := by native_decide

#print axioms upperExcept180To182_coarse_checked
#print axioms upperExcept180To182_band27_checked
#print axioms upperExcept180To182_band28_checked
#print axioms upperExcept180To182_band29_checked
#print axioms upperExcept180To182_band30_checked
#print axioms upperExcept180To182_band31_checked
end Nuttall
