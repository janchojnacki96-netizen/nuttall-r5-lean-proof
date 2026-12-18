import Nuttall.DeficitICauchyActualCentralNativeShortSources

/-! The actual central-chart arclength size and speed constants
are selected once on the full physical saddle family, before
the particular saddle, width, bank, or graph interval. -/

open Complex Set
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.RightStripBoundary Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds

noncomputable section

namespace Nuttall.DeficitI

structure D8CentralNativeUniformData (C E X R₀ : ℝ) where
  countCap : ℝ
  speedCap : ℝ
  countCap_pos : 0 < countCap
  speedCap_pos : 0 < speedCap
  actual :
    ∀ {p : PhaseParameterVector}, p ∈ saddleParamDomain C E →
    ∀ {l r : ℝ}, -(p 1) < l → l ≤ r → r < p 1 →
    ∀ (right : Bool) {ρ : ℝ}, 0 < ρ → ρ ≤ R₀ →
    let χ := closedZeroCoordinate (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) X
    let G := fun y => χ y+sideSign right*ρ
    ∃ N : D8NativeCentralCells (graphPoint G) l r ρ,
      (N.count : ℝ) ≤ countCap/ρ ∧
      CauchyPhysicalGraphHeightBudget N.parentPoint G N.parentLength l r speedCap

theorem d8ActualCentralNativeUniform_nonempty
    {C E X R₀ : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X) (hR₀ : 0 < R₀) :
    Nonempty (D8CentralNativeUniformData C E X R₀) := by
  obtain ⟨B,hB,V,hV,H⟩ := d8ActualCentralTranslate_nativeShortSourcesWithHeightBudget hE hX hR₀
  exact ⟨⟨B,V,hB,hV,H⟩⟩

def d8ActualCentralNativeUniform
    {C E X R₀ : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X) (hR₀ : 0 < R₀) :
    D8CentralNativeUniformData C E X R₀ :=
  Classical.choice (d8ActualCentralNativeUniform_nonempty hE hX hR₀)

end Nuttall.DeficitI
