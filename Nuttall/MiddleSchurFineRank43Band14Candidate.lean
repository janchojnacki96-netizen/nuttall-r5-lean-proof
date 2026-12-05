import Nuttall.MiddleSchurFastBand
namespace Nuttall
def fineRank43K14 : MiddleSchurFineGroupData :=
  ⟨43,43,135,14,(Array.replicate 12 #[]).push (#[ ⟨11554732681,11630987051,-325521,-151510,-326283⟩, ⟨11479958716,11554732684,-151721,94688,-152800⟩, ⟨11406617863,11479958719,-78562,96142,-79327⟩, ⟨11334664921,11406617866,-172751,208816,-174422⟩ ])⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineRank43K14_checked : fineRank43K14.fastBand 14 = true := by native_decide
#print axioms fineRank43K14_checked
end Nuttall
