import Nuttall.MiddleSchurFastBand

namespace Nuttall

/-- A single verified grouped band gives the analytic sign wherever the
point is in that active-knot band. The band need not be packaged with
the other bands or use the same rank grouping as they do. -/
theorem MiddleSchurFineGroupData.soundFastBand (d : MiddleSchurFineGroupData)
    {r K : ℕ} (hR : 16 ≤ d.firstRank) (hr : d.firstRank ≤ r) (hr' : r ≤ d.lastRank)
    (hK : 2 ≤ K) (hK' : K ≤ 100) {u : ℝ} (hu : 0 < u)
    (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hb : d.fastBand K = true) : 0 < shiftedMomentWronskian r r u := by
  let l := r-1
  have he : l+1=r := by dsimp [l]; omega
  rw [← he]
  change (schurCoarseCellCheck d.firstRank d.lastRank K (schurCoarseCache d.firstRank) ||
      (List.range 4).all (fun p =>
        (d.cell K p).groupQuarterFast d.firstRank d.lastRank K p 12 (schurCoarseCache d.firstRank))) = true at hb
  rcases Bool.or_eq_true_iff.mp hb with hCoarse | hFine
  · exact schur_coarseCell_sound (l:=l) (by omega) (by omega) (by omega) (by omega)
      hK (by omega) hu hactive hno hCoarse
  · obtain ⟨p,hp,hv⟩ := schurV_exists_quarter (schurV_mem_window hK hu hactive)
    exact (d.cell K p).groupQuarterFast_sound
      (by omega) (by omega) (by omega) (by omega) hK hK' hp
      hu hactive hno hv (List.all_eq_true.mp hFine p (List.mem_range.mpr hp))

#print axioms MiddleSchurFineGroupData.soundFastBand

end Nuttall
