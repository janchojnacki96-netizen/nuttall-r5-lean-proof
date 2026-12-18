import Nuttall.DeficitIIFirstModeNativeChildStationaryEndpoints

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
  simpa only [add_comm] using (firstMode_native_child_interior_coord D hs).1

end
end Nuttall.DeficitII
