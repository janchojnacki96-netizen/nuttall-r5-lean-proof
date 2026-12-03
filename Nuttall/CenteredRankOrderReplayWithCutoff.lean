import Nuttall.CenteredRankOrderReplay
import Nuttall.CenteredRankPureBridge

namespace Nuttall

open SmallRankCentralGrid

private theorem centeredOrderGrid_cells (b K : ℕ) :
    List.range' (CenteredPure.orderBandFirst K) (CenteredPure.orderBandCount b K) =
      gridCells 128 b K :=
  CenteredPure.GridGeometry.orderBand_cells_eq b K

/-- Proof-level assembly of independent leading-order replays. Every
order supplies an exact Boolean, and the analytic theorem supplies all
between-node, knot, and tail cases. -/
theorem signs_of_centered_order_grid_with_cutoff {r Kmax : ℕ}
    (hlo : 9 ≤ r) (hhi : r ≤ 32) (hb : Kmax ≤ 12)
    (hk : checkScalarCutoffIndex (smallRankFiniteSliceCutoff r).cutoffHundredths Kmax = true)
    (hc : ∀ q ∈ List.range' 1 r,
      CenteredPure.checkOrderGridHorner r q (smallRankFiniteSliceCutoff r).cutoffHundredths
        Kmax = true) :
    signRegularWronskians (2*r) r := by
  apply signs_of_order_bands (H := 128) (depth := 4) (centeredShiftBackendRounded r) true (by omega) hhi (by decide) hb hk
  intro q hq K hK
  have hql : q ≤ r := by
    rw [List.mem_range'_1] at hq
    omega
  have H := hc q hq
  rw [CenteredPure.checkOrderGridHorner_eq] at H
  have H' := List.all_eq_true.mp H K hK
  rw [CenteredPure.checkSingleChunk_eq _ _ _ _ _ _ hql,centeredOrderGrid_cells] at H'
  exact H'

#print axioms signs_of_centered_order_grid_with_cutoff

end Nuttall
