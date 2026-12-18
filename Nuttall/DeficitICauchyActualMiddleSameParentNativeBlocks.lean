import Mathlib.Order.Interval.Set.Infinite
import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitICauchyNativeCellTouchingBlock

/-! Exact same-parent off-diagonal rows on each native middle graph.
Finite physical contacts force the true arclength intervals to have
disjoint interiors. The signed-height chord then gives a Schur
bound even for a neighboring pair; no equal-grid assertion or count
factor is needed. -/

open Complex Set MeasureTheory

noncomputable section

namespace Nuttall.DeficitI

namespace CauchyPhysicalNativeArcRefinement

theorem ordered_of_finiteCellContacts
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    (hInj : InjOn W.parentPoint (Icc 0 W.parentLength))
    {i j : Fin W.cells.count} (hij : i ≠ j) :
    W.start i+W.length ≤ W.start j ∨ W.start j+W.length ≤ W.start i := by
  by_contra h
  have h1 : W.start j < W.start i+W.length := lt_of_not_ge (fun H => h (Or.inl H))
  have h2 : W.start i < W.start j+W.length := lt_of_not_ge (fun H => h (Or.inr H))
  have hL : 0 < W.length := by linarith only [h1,h2]
  let l := max (W.start i) (W.start j)
  let r := min (W.start i+W.length) (W.start j+W.length)
  have hlt : l < r := by
    apply lt_min
    · exact max_lt (by linarith only [hL]) h1
    · exact max_lt h2 (by linarith only [hL])
  have hMem (k : Fin W.cells.count) {x : ℝ}
      (hx : x ∈ Icc (W.start k) (W.start k+W.length)) :
      W.parentPoint x ∈ (W.cells.source k).closedSource := by
    let y := x-W.start k
    have hy : y ∈ Icc 0 W.length := by
      change 0 ≤ x-W.start k ∧ x-W.start k ≤ W.length
      exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    have hyA : y ∈ (W.cells.source k).support := (W.chart k).support.symm ▸ hy
    have he : W.start k+y = x := by dsimp only [y]; ring
    exact subset_closure ⟨y,hyA,((W.chart k).point hyA).trans (congrArg W.parentPoint he)⟩
  have hI (x : ℝ) (hx : x ∈ Ioo l r) :
      x ∈ Icc (W.start i) (W.start i+W.length) := by
    exact ⟨((le_max_left (W.start i) (W.start j)).trans hx.1.le),
      hx.2.le.trans (min_le_left (W.start i+W.length) (W.start j+W.length))⟩
  have hJ (x : ℝ) (hx : x ∈ Ioo l r) :
      x ∈ Icc (W.start j) (W.start j+W.length) := by
    exact ⟨((le_max_right (W.start i) (W.start j)).trans hx.1.le),
      hx.2.le.trans (min_le_right (W.start i+W.length) (W.start j+W.length))⟩
  have hPar : Ioo l r ⊆ Icc 0 W.parentLength := by
    intro x hx
    have hi := (W.chart i).boundedParameterInterval
    exact ⟨hi.1.trans (hI x hx).1,(hI x hx).2.trans hi.2⟩
  have hImg : W.parentPoint '' Ioo l r ⊆
      (W.cells.source i).closedSource ∩ (W.cells.source j).closedSource := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hMem i (hI x hx),hMem j (hJ x hx)⟩
  have hFinite := ((W.cells.finiteContacts i j hij).subset hImg).of_finite_image (hInj.mono hPar)
  exact (Set.Ioo_infinite hlt).not_finite hFinite

set_option maxHeartbeats 800000 in
theorem chord_sameParent_nativeCells_blocks
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    {c : ℝ} (hc : 0 < c)
    (hChord : ∀ s ∈ Icc 0 W.parentLength, ∀ t ∈ Icc 0 W.parentLength,
      c*|t-s| ≤ ‖W.parentPoint t-W.parentPoint s‖)
    {i j : Fin W.cells.count} (hij : i ≠ j)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
      CauchyEndpointBlockRep (W.cells.source i).support (W.cells.source j).support
        (W.cells.source i).point (W.cells.source j).point (W.cells.source j).tangent σ T ∧
      CauchyEndpointBlockRep (W.cells.source j).support (W.cells.source i).support
        (W.cells.source j).point (W.cells.source i).point (W.cells.source i).tangent τ U := by
  have hInj : InjOn W.parentPoint (Icc 0 W.parentLength) := by
    intro s hs t ht he
    by_contra hn
    have hp : 0 < c*|t-s| := mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))
    have hn' := hChord s hs t ht
    rw [he,sub_self,norm_zero] at hn'
    exact (not_lt_of_ge hn') hp
  have ordered (i j : Fin W.cells.count) (hOrd : W.start i+W.length ≤ W.start j)
      {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
      ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*c) ∧ ‖U‖ ≤ 1/(2*c) ∧
        CauchyEndpointBlockRep (W.cells.source i).support (W.cells.source j).support
          (W.cells.source i).point (W.cells.source j).point (W.cells.source j).tangent σ T ∧
        CauchyEndpointBlockRep (W.cells.source j).support (W.cells.source i).support
          (W.cells.source j).point (W.cells.source i).point (W.cells.source i).tangent τ U := by
    apply (W.chart i).touchingBlocks_actual (W.chart j) true false hσ hτ hc
    intro s hs t ht
    let s' := W.length-s
    have hs' : s' ∈ Icc 0 W.length := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    have hsA : s' ∈ (W.cells.source i).support := (W.chart i).support.symm ▸ hs'
    have htB : t ∈ (W.cells.source j).support := (W.chart j).support.symm ▸ ht
    have hi := (W.chart i).parentParameter_mem s' hsA
    have hj := (W.chart j).parentParameter_mem t htB
    have hDir : s+t ≤ (W.start j+t)-(W.start i+s') := by
      dsimp only [s']
      linarith only [hOrd]
    have hDiff : 0 ≤ (W.start j+t)-(W.start i+s') :=
      (add_nonneg hs.1 ht.1).trans hDir
    change c*(s+t) ≤ ‖(W.cells.source i).point s'-(W.cells.source j).point t‖
    rw [(W.chart i).point hsA,(W.chart j).point htB,norm_sub_rev]
    have hC := hChord (W.start i+s') hi (W.start j+t) hj
    rw [abs_of_nonneg hDiff] at hC
    exact (mul_le_mul_of_nonneg_left hDir hc.le).trans hC
  rcases W.ordered_of_finiteCellContacts hInj hij with h|h
  · exact ordered i j h hσ hτ
  · obtain ⟨U,T,hU,hT,hUR,hTR⟩ := ordered j i h hτ hσ
    exact ⟨T,U,hT,hU,hTR,hUR⟩

set_option maxHeartbeats 800000 in
theorem graph_sameParent_nativeCells_blocks
    {A : CauchyAnalyticSource} (W : CauchyPhysicalNativeArcRefinement A)
    {g : ℝ → ℝ} {lo hi V : ℝ}
    (H : CauchyPhysicalGraphHeightBudget W.parentPoint g W.parentLength lo hi V)
    {i j : Fin W.cells.count} (hij : i ≠ j)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ 1/(2*V⁻¹) ∧ ‖U‖ ≤ 1/(2*V⁻¹) ∧
      CauchyEndpointBlockRep (W.cells.source i).support (W.cells.source j).support
        (W.cells.source i).point (W.cells.source j).point (W.cells.source j).tangent σ T ∧
      CauchyEndpointBlockRep (W.cells.source j).support (W.cells.source i).support
        (W.cells.source j).point (W.cells.source i).point (W.cells.source i).tangent τ U := by
  exact W.chord_sameParent_nativeCells_blocks (inv_pos.mpr H.speed_pos) H.chord hij hσ hτ

end CauchyPhysicalNativeArcRefinement

end Nuttall.DeficitI
