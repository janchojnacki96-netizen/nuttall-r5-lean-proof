import Nuttall.MiddleSchurFastBand
namespace Nuttall
def fineRank44K14 : MiddleSchurFineGroupData :=
  ⟨44,44,135,14,(Array.replicate 12 #[]).push (#[ ⟨11554732681,11630987051,61183,80373,61098⟩, ⟨11479958716,11554732684,-201398,65460,-202567⟩, ⟨11406617863,11479958719,-228356,-133360,-228772⟩, ⟨11334664921,11406617866,-536062,-138391,-537804⟩ ])⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineRank44K14_checked : fineRank44K14.fastBand 14 = true := by native_decide
#print axioms fineRank44K14_checked
end Nuttall
