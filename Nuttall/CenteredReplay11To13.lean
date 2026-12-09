import Nuttall.CenteredReplay11To13Arithmetic
import Nuttall.CenteredSmallRankCertificates

namespace Nuttall

theorem signs_two_mul_rank11To13 {r : ℕ} (hlo : 11 ≤ r) (hhi : r ≤ 13) :
    signRegularWronskians (2*r) r :=
  signs_of_centered_smallRank_replay (by omega) (by omega)
    (replay11To13_checked r (Finset.mem_Icc.mpr ⟨hlo,hhi⟩))

#print axioms signs_two_mul_rank11To13

end Nuttall
