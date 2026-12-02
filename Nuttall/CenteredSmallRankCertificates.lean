import Nuttall.CenteredSmallRankReplayKernel
import Nuttall.CenteredSmallRankGrid

namespace Nuttall

theorem centeredSmallRankCutoffs_checked :
    ∀ r ∈ Finset.Icc 11 32,
      centeredSmallRankLastIndex r ≤ 12 ∧
        checkScalarCutoffIndex (smallRankFiniteSliceCutoff r).cutoffHundredths
          (centeredSmallRankLastIndex r) = true := by
  decide +kernel

theorem signs_of_centered_smallRank_replay {r : ℕ} (hlo : 11 ≤ r) (hhi : r ≤ 32)
    (hc : centeredSmallRankReplay r = true) : signRegularWronskians (2*r) r := by
  obtain ⟨hb,hk⟩ := centeredSmallRankCutoffs_checked r (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)
  exact signs_of_centered_smallRank_check (by omega) hhi (by decide) hb hk hc

#print axioms signs_of_centered_smallRank_replay

end Nuttall
