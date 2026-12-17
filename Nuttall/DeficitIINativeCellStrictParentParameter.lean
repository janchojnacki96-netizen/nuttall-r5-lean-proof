import Nuttall.DeficitICauchyActualNativeShortRadialSources

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
noncomputable section
set_option autoImplicit false

/-- An interior point of a literal native cell is interior in its parent.
The proof uses the actual translated support, including both closed ends. -/
theorem native_cell_shift_mem_parent_open
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ ℓ s : ℝ}
    (D : CauchyNativeParentArcCell A γ v L a κ ℓ) (hs : s ∈ Ioo 0 ℓ) :
    s + a ∈ Ioo 0 L := by
  have ha := D.parentParameter_mem 0 (by rw [D.support]; exact ⟨le_rfl,hs.1.le.trans hs.2.le⟩)
  have hb := D.parentParameter_mem ℓ (by rw [D.support]; exact ⟨hs.1.le.trans hs.2.le,le_rfl⟩)
  rw [mem_Icc,add_zero] at ha
  exact ⟨by linarith only [ha.1,hs.1],by linarith only [hb.2,hs.2]⟩

end
end Nuttall.DeficitII
