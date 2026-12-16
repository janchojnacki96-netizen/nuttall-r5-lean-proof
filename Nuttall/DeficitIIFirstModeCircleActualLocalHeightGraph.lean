import Nuttall.DeficitIActualNativeCircleHeightBandRowsWithFragments
import Nuttall.DeficitID10NativeBoundaryData

namespace Nuttall.DeficitII
open Complex Set Filter Metric Nuttall.DeficitI TruncatedDeformation
open scoped Topology
noncomputable section

/-- At every unmarked height on the actual native circle cell, obtain
the sorted local graph used by the physical bank lemmas. The graph
stays on this precise indexed cell, not merely on the circle carrier. -/
theorem firstMode_native_circle_local_height_graph_at_unmarked
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} (tip : Bool) (cell : Fin 24)
    (k : Fin (d8StoppedArcParents E N R (Sum.inl (tip,.inl cell))).count)
    {levels : Set ℝ} (hLevels : levels.Finite)
    (hFirst : ((E tip).cellPoint cell 0).im ∈ levels)
    (hLast : ((E tip).cellPoint cell ((E tip).cellLen cell)).im ∈ levels)
    (hLo : (E tip).chart.tip.im-(E tip).ρ ∈ levels)
    (hHi : (E tip).chart.tip.im+(E tip).ρ ∈ levels)
    {w : ℂ} :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,.inl cell),k⟩
    let A := d10StoppedSource E N R i
    w ∈ A.closedSource → w.im ∉ levels →
    ∃ (lo hi : ℝ) (X : ℝ → ℝ),
      w.im∈Ioo lo hi ∧ ContinuousAt X w.im ∧ w.re=X w.im ∧
      ∀ y∈Ioo lo hi, cartPoint (X y) y∈A.closedSource := by
  intro i A hOn hNot
  have hOpen : IsOpen levelsᶜ := hLevels.isClosed.isOpen_compl
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hOpen w.im hNot
  let lo := w.im-δ
  let hi := w.im+δ
  have hwY : w.im∈Ioo lo hi := ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
  have hGap : Disjoint (Ioo lo hi) levels := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hyL
    have hyB : y∈ball w.im δ := by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by dsimp [lo] at hy; linarith only [hy.1],
        by dsimp [hi] at hy; linarith only [hy.2]⟩
    exact hBall hyB hyL
  obtain ⟨rows,_⟩ := actual_native_circle_cell_height_band_rows_with_fragments
    (E tip) cell hwY hLevels hGap hFirst hLast hLo hHi
  obtain ⟨j,hW,_⟩ := rows.complete w hOn hwY
  exact ⟨lo,hi,rows.X j,hwY,(rows.jet j w.im hwY).1.continuousAt,hW,rows.point j⟩

end
end Nuttall.DeficitII
