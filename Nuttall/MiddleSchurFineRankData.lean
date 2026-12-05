import Nuttall.SchurFineSound
import Nuttall.MiddleParityRows
import Nuttall.FiniteScalarBlockCover
import Nuttall.ShiftDeterminantMargin

namespace Nuttall

/-- A rank's list of proposed signed bounds, arranged by active index
starting at two and, within each active index, by the four logarithmic
quarters. The coarse check is tried first. -/
structure MiddleSchurFineRankData where
  rank : ℕ
  cutoffHundredths : ℕ
  lastIndex : ℕ
  cells : Array (Array SchurFineCellData)

def MiddleSchurFineRankData.cell (d : MiddleSchurFineRankData) (K p : ℕ) :
    SchurFineCellData :=
  (d.cells[K-2]?.getD #[])[p]?.getD ⟨0,0,0,0,0⟩

def MiddleSchurFineRankData.check (d : MiddleSchurFineRankData) : Bool :=
  let t := schurCoarseCache d.rank
  (decide (16 ≤ d.rank ∧ d.lastIndex ≤ 100) &&
    checkScalarCutoffIndex d.cutoffHundredths d.lastIndex) &&
  (List.range' 2 (d.lastIndex-1)).all fun K =>
    schurCoarseCellCheck d.rank d.rank K t ||
      (List.range 4).all fun p =>
        (d.cell K p).mixedCheck d.rank d.rank (d.rank-1) K p 12 t

theorem MiddleSchurFineRankData.sound (d : MiddleSchurFineRankData)
    (hc : d.check = true) {u : ℝ} (hu : 0 < u)
    (hub : u ≤ (d.cutoffHundredths:ℝ)/100)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian d.rank d.rank u := by
  let t := schurCoarseCache d.rank
  let K := lastActiveTheta u
  let l := d.rank-1
  simp only [MiddleSchurFineRankData.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hr,hMax⟩,hCut⟩,hC⟩ := hc
  by_cases hk : K < 2
  · have H := symmetric_margin_of_middle_initial (p:=d.rank) (k:=d.rank) hr
      (by omega) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno
      (by simpa only [show 2*d.rank-d.rank+d.rank-2=d.rank+d.rank-2 by omega] using H)
  · have hK₀ : 2 ≤ K := by omega
    have hK₁ : K ≤ d.lastIndex :=
      lastActiveTheta_le_cutoff_index hub (scalarCutoffIndex_bounds hCut).2
    have he : l+1=d.rank := by dsimp [l]; omega
    rw [← he]
    have hD := List.all_eq_true.mp hC K (by rw [List.mem_range'_1]; omega)
    rcases Bool.or_eq_true_iff.mp hD with hCoarse | hFine
    · exact schur_coarseCell_sound (l:=l) (by omega) (by omega) (by omega) (by omega)
        hK₀ (by omega) hu rfl hno hCoarse
    · obtain ⟨p,hp,hv⟩ := schurV_exists_quarter (schurV_mem_window hK₀ hu (K:=K) rfl)
      exact (d.cell K p).mixed_sound
        (by omega) (by omega) (by omega) (by omega) hK₀ (hK₁.trans hMax) hp
        hu rfl hno hv (List.all_eq_true.mp hFine p (List.mem_range.mpr hp))

#print axioms MiddleSchurFineRankData.sound

end Nuttall
