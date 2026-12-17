import Nuttall.DeficitIIFirstModeMiddleAERegularHeight
import Nuttall.DeficitIActualStoppedNativeUnifiedHeightEvents

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
noncomputable section
set_option autoImplicit false

/-- On every actual middle/splice child the exact physical event
calendar is negligible for the child's native arclength volume.
The endpoint, contact, ray-entry and stationary marks use the
same E/M/R indices as the eventual trace calculation. -/
theorem firstMode_native_middle_ae_off_unified_height_events
    (G : D10ActualStoppedContour)
    (circle : Bool→ℝ) (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    {N NK : Set ℂ} (hN : N.Finite) (hNK : NK.Finite) {extra : Set ℝ} (hExtra : extra.Finite)
    (stat : D8StoppedArcIndex G.E G.N G.R → Set ℝ) (hStat : ∀ j, (stat j).Finite)
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {a b speed : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength a b speed) :
    let RR := d8StoppedArcParents G.E G.N G.R
    let A := CauchyPhysicalNativeCells.physicalSource RR
    let endpt := d8StoppedNativeHeightEndpoint G.E G.N G.R
    let Nodes := CauchyPhysicalNativeCells.contactNodes RR N
    let Levels := extra ∪ (Complex.im '' (Nodes∪NK)) ∪
      (range (fun j => ((A j).point 0).im) ∪ range (fun j => ((A j).point (endpt j)).im)) ∪
      (range (fun tip : Bool => ((G.E tip).outRay 0).im) ∪ ⋃ j, stat j)
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    Levels.Finite ∧
    ∀ᵐ s ∂volume.restrict (A i).support,
      s ∈ Ioo 0 (G.R right (Sum.inr splice)).length ∧
      ((A i).point s).im ∉ Levels ∧ ((A i).point s).im ≠ 0 := by
  intro RR A endpt Nodes Levels i
  have hFin : Levels.Finite :=
    (actual_stopped_native_unified_height_events G.E G.N G.R circle hCircle hN hNK hExtra stat hStat).1
  exact ⟨hFin,firstMode_native_middle_ae_regular_height G right splice child B hFin⟩

end
end Nuttall.DeficitII
