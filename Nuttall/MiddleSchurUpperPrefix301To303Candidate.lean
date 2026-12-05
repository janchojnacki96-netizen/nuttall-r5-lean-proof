import Nuttall.MiddleSchurFastBand
namespace Nuttall
def upperPrefix301To303 : MiddleSchurFineGroupData :=
  ⟨301,303,187,42,(Array.replicate 40 #[]).push (#[⟨16128786962,16154231492,-138646,134451,-139842⟩, ⟨16103462291,16128786965,-149291,46598,-150149⟩, ⟨16078256537,16103462294,-177166,21582,-178037⟩, ⟨16053168772,16078256540,-349556,173069,-351845⟩])⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperPrefix301To303_coarse_checked : schurCoarseRangeCheck 301 303 41 = true := by native_decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem upperPrefix301To303_last_checked : upperPrefix301To303.fastBand 42 = true := by native_decide
#print axioms upperPrefix301To303_coarse_checked
#print axioms upperPrefix301To303_last_checked
end Nuttall
