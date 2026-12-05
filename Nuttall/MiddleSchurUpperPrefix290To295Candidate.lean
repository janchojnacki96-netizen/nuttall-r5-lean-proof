import Nuttall.MiddleSchurFastBand
namespace Nuttall
def upperPrefix290To295 : MiddleSchurFineGroupData :=
  ⟨290,295,186,41,(Array.replicate 39 #[]).push (#[⟨16027105438,16053168775,-201656,156524,-203225⟩, ⟨16001168639,16027105441,-203760,171439,-205403⟩, ⟨15975357354,16001168642,-199306,210398,-201100⟩, ⟨15949670576,15975357357,-268898,145467,-270713⟩])⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperPrefix290To295_coarse_checked : schurCoarseRangeCheck 290 295 40 = true := by native_decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperPrefix290To295_last_checked : upperPrefix290To295.fastBand 41 = true := by native_decide
#print axioms upperPrefix290To295_coarse_checked
#print axioms upperPrefix290To295_last_checked
end Nuttall
