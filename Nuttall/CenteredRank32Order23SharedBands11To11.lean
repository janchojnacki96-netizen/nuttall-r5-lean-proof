import Nuttall.CenteredRankSharedBandSlices
namespace Nuttall
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem centeredRank32Order23SharedBands11To11_checked :
    CenteredPure.checkOrderGridSharedBandSlice 32 23 127 11 1 = true := by native_decide
#print axioms centeredRank32Order23SharedBands11To11_checked
end Nuttall
