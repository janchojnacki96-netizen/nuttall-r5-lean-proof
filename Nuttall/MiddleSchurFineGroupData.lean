import Nuttall.SchurFineGroupSound
import Nuttall.MiddleSchurFineRankData

namespace Nuttall

structure MiddleSchurFineGroupData where
  firstRank : ℕ
  lastRank : ℕ
  cutoffHundredths : ℕ
  lastIndex : ℕ
  cells : Array (Array SchurFineCellData)

def MiddleSchurFineGroupData.cell (d : MiddleSchurFineGroupData) (K p : ℕ) : SchurFineCellData :=
  (d.cells[K-2]?.getD #[])[p]?.getD ⟨0,0,0,0,0⟩

def MiddleSchurFineGroupData.check (d : MiddleSchurFineGroupData) : Bool :=
  let t := schurCoarseCache d.firstRank
  (decide (16 ≤ d.firstRank ∧ d.lastIndex ≤ 100) &&
    checkScalarCutoffIndex d.cutoffHundredths d.lastIndex) &&
  (List.range' 2 (d.lastIndex-1)).all fun K =>
    schurCoarseCellCheck d.firstRank d.lastRank K t ||
      (List.range 4).all fun p =>
        (d.cell K p).groupQuarterCheck d.firstRank d.lastRank K p 12 t

theorem MiddleSchurFineGroupData.sound (d : MiddleSchurFineGroupData)
    (hc : d.check = true) {r : ℕ} (hr : d.firstRank ≤ r) (hr' : r ≤ d.lastRank)
    {u : ℝ} (hu : 0 < u) (hub : u ≤ (d.cutoffHundredths:ℝ)/100)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian r r u := by
  let t := schurCoarseCache d.firstRank
  let K := lastActiveTheta u
  let l := r-1
  simp only [MiddleSchurFineGroupData.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hr₀,hMax⟩,hCut⟩,hC⟩ := hc
  have hr₁ := hr₀.trans hr
  by_cases hk : K < 2
  · have H := symmetric_margin_of_middle_initial (p:=r) (k:=r) hr₁
      (by omega) le_rfl le_rfl hu hk
    exact shiftedMomentWronskian_pos_of_symmetric_margin le_rfl hu hno
      (by simpa only [show 2*r-r+r-2=r+r-2 by omega] using H)
  · have hK₀ : 2 ≤ K := by omega
    have hK₁ : K ≤ d.lastIndex :=
      lastActiveTheta_le_cutoff_index hub (scalarCutoffIndex_bounds hCut).2
    have he : l+1=r := by dsimp [l]; omega
    rw [← he]
    have hD := List.all_eq_true.mp hC K (by rw [List.mem_range'_1]; omega)
    rcases Bool.or_eq_true_iff.mp hD with hCoarse | hFine
    · exact schur_coarseCell_sound (l:=l) (by omega) (by omega) (by omega) (by omega)
        hK₀ (by omega) hu rfl hno hCoarse
    · obtain ⟨p,hp,hv⟩ := schurV_exists_quarter (schurV_mem_window hK₀ hu (K:=K) rfl)
      exact (d.cell K p).groupQuarter_sound
        (by omega) (by omega) (by omega) (by omega) hK₀ (hK₁.trans hMax) hp
        hu rfl hno hv (List.all_eq_true.mp hFine p (List.mem_range.mpr hp))

#print axioms MiddleSchurFineGroupData.sound

end Nuttall
