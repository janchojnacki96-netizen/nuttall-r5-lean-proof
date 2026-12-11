import Nuttall.DeficitICauchyActualStoppedLipSources
import Nuttall.DeficitICauchyActualMiddleSameParentNativeBlocks
import Nuttall.DeficitICauchyActualOrderedMiddleNativeBlocks
import Nuttall.DeficitICauchyActualOppositeMiddleSameHeightNativeBlocks

/-! Exact middle offdiagonals of the two actual opened banks.
Case-split the real two banks and three original-height bands
on the already chosen native sources. -/

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation Nuttall.DeficitI.LensGlobalBlend
noncomputable section
namespace Nuttall.DeficitI

abbrev D8MiddleNativeIndex
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) :=
  Σ k : Bool × Option Bool, Fin (R k.1 (.inr k.2)).cells.count

def d8MiddleNativeSource
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j)) (i : D8MiddleNativeIndex R) :
    CauchyAnalyticSource :=
  (R i.1.1 (.inr i.1.2)).cells.source i.2

def d8MiddleLower (lL rL u₀ : ℝ) : Option Bool → ℝ
  | some false => lL
  | none => rL
  | some true => u₀

def d8MiddleUpper (rL u₀ u₁ : ℝ) : Option Bool → ℝ
  | some false => rL
  | none => u₀
  | some true => u₁

def d8MiddleGraphFn (gL gC gU : ℝ → ℝ) : Option Bool → ℝ → ℝ
  | some false => gL
  | none => gC
  | some true => gU

theorem d8MiddleVerticalBands_ordered {lL rL u₀ u₁ : ℝ} (h : rL ≤ u₀)
    (k j : Option Bool) (hkj : k ≠ j) :
    d8MiddleUpper rL u₀ u₁ k ≤ d8MiddleLower lL rL u₀ j ∨
    d8MiddleUpper rL u₀ u₁ j ≤ d8MiddleLower lL rL u₀ k := by
  rcases k with _|(_|_) <;> rcases j with _|(_|_) <;>
    simp_all [d8MiddleUpper,d8MiddleLower]

def d8MiddleSpeedMax (V : Option Bool → ℝ) : ℝ :=
  max (V none) (max (V (some false)) (V (some true)))

def d8MiddleOperatorCap (V : Option Bool → ℝ) (c : ℝ) : ℝ :=
  max (d8MiddleSpeedMax V/2) ((d8MiddleSpeedMax V+1)/(2*Real.pi*c))

private theorem d8MiddleSpeed_le_max (V : Option Bool → ℝ) (j : Option Bool) :
    V j ≤ d8MiddleSpeedMax V := by
  rcases j with _|(_|_)
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 1200000 in
theorem d8MiddleNative_allBlocks_of_actualHeights
    {M : Bool → D8StoppedLipParent → CauchyAnalyticSource}
    (R : ∀ bank j, CauchyPhysicalNativeArcRefinement (M bank j))
    (gL gC gU : Bool → ℝ → ℝ) (V : Option Bool → ℝ)
    {ρ c lL rL u₀ u₁ : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hOrder : rL ≤ u₀)
    (hγ : ∀ bank j, CauchyPhysicalGraphHeightBudget (R bank (.inr j)).parentPoint
      (d8MiddleGraphFn (gL bank) (gC bank) (gU bank) j)
      (R bank (.inr j)).parentLength (d8MiddleLower lL rL u₀ j) (d8MiddleUpper rL u₀ u₁ j) (V j))
    (hLength : ∀ bank j, (R bank (.inr j)).length ≤ ρ)
    (hGap : ∀ j y, y ∈ Icc (d8MiddleLower lL rL u₀ j) (d8MiddleUpper rL u₀ u₁ j) →
      c*ρ ≤ ‖graphPoint (d8MiddleGraphFn (gL true) (gC true) (gU true) j) y -
        graphPoint (d8MiddleGraphFn (gL false) (gC false) (gU false) j) y‖)
    (i j : D8MiddleNativeIndex R) (hij : i ≠ j)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let A := d8MiddleNativeSource R
    ∃ T U : CauchyArcOp, ‖T‖ ≤ d8MiddleOperatorCap V c ∧ ‖U‖ ≤ d8MiddleOperatorCap V c ∧
      CauchyEndpointBlockRep (A i).support (A j).support (A i).point (A j).point (A j).tangent σ T ∧
      CauchyEndpointBlockRep (A j).support (A i).support (A j).point (A i).point (A i).tangent τ U := by
  intro A
  let B := d8MiddleSpeedMax V
  let K := d8MiddleOperatorCap V c
  have hV (j : Option Bool) : 0 < V j := (hγ false j).speed_pos
  have hB : 0 < B := (hV none).trans_le (d8MiddleSpeed_le_max V none)
  have hInv (j : Option Bool) : B⁻¹ ≤ (V j)⁻¹ := by
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (hV j) (d8MiddleSpeed_le_max V j)
  have hSchur (d : ℝ) (hd : 0 < d) (h : B⁻¹ ≤ d) : 1/(2*d) ≤ K := by
    have h₀ : 1/(2*d) ≤ B/2 := by
      apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hd)).2
      have H := mul_le_mul_of_nonneg_left h hB.le
      rw [mul_inv_cancel₀ hB.ne'] at H
      calc
        _ ≤ B*d := H
        _ = _ := by ring
    exact h₀.trans (le_max_left _ _)
  have hSep (k : Option Bool) : 1/(2*Real.pi*(c/(V k+1))) ≤ K := by
    have hV₁ : 0 < V k+1 := add_pos (hV k) zero_lt_one
    calc
      _ = (V k+1)/(2*Real.pi*c) := by
        field_simp [hV₁.ne',hc.ne',Real.pi_ne_zero] <;> ring
      _ ≤ (B+1)/(2*Real.pi*c) := div_le_div_of_nonneg_right
        (by linarith only [d8MiddleSpeed_le_max V k]) (by positivity)
      _ ≤ _ := le_max_right _ _
  obtain ⟨⟨b₁,k₁⟩,i⟩ := i
  obtain ⟨⟨b₂,k₂⟩,j⟩ := j
  by_cases hRegion : k₁ = k₂
  · subst k₂
    by_cases hBank : b₁ = b₂
    · subst b₂
      have hCells : i ≠ j := by
        intro h
        exact hij (by cases h; rfl)
      obtain ⟨T,U,hT,hU,hTR,hUR⟩ :=
        (R b₁ (.inr k₁)).graph_sameParent_nativeCells_blocks (hγ b₁ k₁) hCells hσ hτ
      have h := hSchur (V k₁)⁻¹ (inv_pos.mpr (hV k₁)) (hInv k₁)
      exact ⟨T,U,hT.trans h,hU.trans h,hTR,hUR⟩
    · cases b₁ <;> cases b₂
      · exact (hBank rfl).elim
      · obtain ⟨U,T,hU,hT,hUR,hTR⟩ := d8ActualOppositeMiddle_sameHeight_nativeCells_blocks
          ((R true (.inr k₁)).chart j) ((R false (.inr k₁)).chart i)
          (hγ true k₁) (hγ false k₁) hρ hc (hLength true k₁) (hLength false k₁) (hGap k₁) hτ hσ
        exact ⟨T,U,hT.trans (hSep k₁),hU.trans (hSep k₁),hTR,hUR⟩
      · obtain ⟨T,U,hT,hU,hTR,hUR⟩ := d8ActualOppositeMiddle_sameHeight_nativeCells_blocks
          ((R true (.inr k₁)).chart i) ((R false (.inr k₁)).chart j)
          (hγ true k₁) (hγ false k₁) hρ hc (hLength true k₁) (hLength false k₁) (hGap k₁) hσ hτ
        exact ⟨T,U,hT.trans (hSep k₁),hU.trans (hSep k₁),hTR,hUR⟩
      · exact (hBank rfl).elim
  · rcases d8MiddleVerticalBands_ordered (lL := lL) (u₁ := u₁) hOrder k₁ k₂ hRegion with hLt|hGt
    · obtain ⟨T,U,hT,hU,hTR,hUR⟩ := ((R b₁ (.inr k₁)).chart i).orderedPhysicalGraphs_blocks
          ((R b₂ (.inr k₂)).chart j) (hγ b₁ k₁) (hγ b₂ k₂) hLt hσ hτ
      have h := hSchur _ (lt_min (inv_pos.mpr (hV k₁)) (inv_pos.mpr (hV k₂)))
        (le_min (hInv k₁) (hInv k₂))
      exact ⟨T,U,hT.trans h,hU.trans h,hTR,hUR⟩
    · obtain ⟨U,T,hU,hT,hUR,hTR⟩ := ((R b₂ (.inr k₂)).chart j).orderedPhysicalGraphs_blocks
          ((R b₁ (.inr k₁)).chart i) (hγ b₂ k₂) (hγ b₁ k₁) hGt hτ hσ
      have h := hSchur _ (lt_min (inv_pos.mpr (hV k₂)) (inv_pos.mpr (hV k₁)))
        (le_min (hInv k₂) (hInv k₁))
      exact ⟨T,U,hT.trans h,hU.trans h,hTR,hUR⟩

end Nuttall.DeficitI
