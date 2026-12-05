import Nuttall.CenteredReplay14To16FastArithmetic
import Nuttall.CenteredSmallRankCertificates

namespace Nuttall

theorem signs_of_centered_smallRank_replay_fast {r : ℕ} (hlo : 11 ≤ r) (hhi : r ≤ 32)
    (hc : centeredSmallRankReplayFast r = true) : signRegularWronskians (2*r) r := by
  obtain ⟨hb,hk⟩ := centeredSmallRankCutoffs_checked r (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)
  exact SmallRankCentralGrid.signs_of_backend_check (centeredShiftBackendTriangular r) true
    (by omega) hhi (by decide) hb hk hc

theorem signs_two_mul_rank14To16_fast {r : ℕ} (hlo : 14 ≤ r) (hhi : r ≤ 16) :
    signRegularWronskians (2*r) r :=
  signs_of_centered_smallRank_replay_fast (by omega) (by omega)
    (replay14To16Fast_checked r (Finset.mem_Icc.mpr ⟨hlo,hhi⟩))

#print axioms signs_two_mul_rank14To16_fast

end Nuttall
