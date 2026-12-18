import Nuttall.DeficitIIFirstModeNativeSquareEndpointMarks
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Set
noncomputable section
set_option autoImplicit false

/-- A strictly ordered physical height list has no listed height
strictly between consecutive entries. Works for the supplied Y,
not another enumeration of the same finite marks. -/
theorem firstMode_strict_square_heights_open_band_disjoint
    {n : ℕ} (Y : Fin (n+2) → ℝ) (hY : StrictMono Y) (i : Fin (n+1)) :
    Disjoint (Ioo (Y i.castSucc) (Y i.succ)) (range Y) := by
  apply Set.disjoint_left.mpr
  intro y hy hr
  obtain ⟨j,rfl⟩ := hr
  have ha : i.castSucc < j := (hY.lt_iff_lt).mp hy.1
  have hb : j < i.succ := (hY.lt_iff_lt).mp hy.2
  have h₁ : i.val < j.val := ha
  have h₂ : j.val < i.val + 1 := hb
  omega

end
end Nuttall.DeficitII
