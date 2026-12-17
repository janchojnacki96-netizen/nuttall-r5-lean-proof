import Nuttall.DeficitIIFirstModeMiddleHeightInverseTrim
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
noncomputable section
set_option autoImplicit false

/-- Finite exceptional heights (including the real level) and the
two parameter endpoints of an actual native middle/splice child
are null in that same child's arclength measure. -/
theorem firstMode_native_middle_ae_regular_height
    (G : D10ActualStoppedContour)
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {a b speed : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength a b speed)
    {levels : Set ℝ} (hLevels : levels.Finite) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ∀ᵐ s ∂volume.restrict A.support,
      s ∈ Ioo 0 (G.R right (Sum.inr splice)).length ∧
      (A.point s).im ∉ levels ∧ (A.point s).im ≠ 0 := by
  intro i A
  let Rm := G.R right (Sum.inr splice)
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  let H := fun s => (A.point s).im
  let E := A.support ∩ H ⁻¹' insert 0 levels
  have hMono : StrictMonoOn H A.support := native_height_child_strictMono B hc
  have hE : E.Finite :=
    Set.Finite.of_injOn (show MapsTo H E (insert 0 levels) from fun _ hs => hs.2)
      (hMono.injOn.mono (fun _ hs => hs.1)) (hLevels.insert 0)
  let Bad := insert 0 (insert Rm.length E)
  have hb : Bad.Finite := (hE.insert Rm.length).insert 0
  have hAe : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ Bad := by
    apply ae_iff.mpr
    change (volume : Measure ℝ) {s : ℝ | ¬ s ∉ Bad} = 0
    have he : {s : ℝ | ¬ s ∉ Bad} = Bad := by ext s; simp
    rw [he]
    exact hb.measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_mem A.support_measurable, ae_restrict_of_ae hAe] with s hs hBad
  have h0 : s ≠ 0 := fun he => hBad (Or.inl he)
  have hEnd : s ≠ Rm.length := fun he => hBad (Or.inr (Or.inl he))
  have hsI : s ∈ Icc 0 Rm.length := hc.support ▸ hs
  have hMiss : H s ∉ insert 0 levels := fun he => hBad (Or.inr (Or.inr ⟨hs,he⟩))
  exact ⟨⟨lt_of_le_of_ne hsI.1 h0.symm,lt_of_le_of_ne hsI.2 hEnd⟩,
    fun he => hMiss (Or.inr he),fun he => hMiss (Or.inl he)⟩

end
end Nuttall.DeficitII
