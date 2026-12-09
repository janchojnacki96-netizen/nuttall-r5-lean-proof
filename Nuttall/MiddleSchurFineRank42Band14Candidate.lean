import Nuttall.MiddleSchurFastBand
namespace Nuttall
def fineRank42K14 : MiddleSchurFineGroupData :=
  ⟨42,42,134,14,(Array.replicate 12 #[]).push (#[ ⟨11554732681,11630987051,-391671,-273788,-392188⟩, ⟨11479958716,11554732684,-447456,-391461,-447702⟩, ⟨11406617863,11479958719,-413630,-109010,-414964⟩, ⟨11334664921,11406617866,-348193,32073,-349858⟩ ])⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem fineRank42K14_checked : fineRank42K14.fastBand 14 = true := by native_decide
#print axioms fineRank42K14_checked
end Nuttall
