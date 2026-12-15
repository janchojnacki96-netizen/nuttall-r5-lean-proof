import Nuttall.DeficitICauchyPhysicalArclengthHeightReceipts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI
noncomputable section

/-- A quantitative arclength-to-height estimate precludes stationary
heights: subtract the original arclength and differentiate the
resulting monotone function inside its actual interval. -/
theorem firstMode_native_height_derivative_lower
    {L V s d : ℝ} (y : ℝ → ℝ)
    (hs : s ∈ Ioo 0 L) (hd : HasDerivAt y d s)
    (hRate : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, u ≤ v → v-u ≤ V*(y v-y u)) :
    1 ≤ V*d := by
  let f := fun t => V*y t-t
  have hm : MonotoneOn f (Icc 0 L) := by
    intro u hu v hv huv
    have h := hRate u hu v hv huv
    dsimp [f]
    linarith only [h]
  have hu : UniqueDiffWithinAt ℝ (Icc 0 L) s :=
    uniqueDiffOn_Icc (hs.1.trans hs.2) s ⟨hs.1.le,hs.2.le⟩
  have hh : HasDerivAt f (V*d-1) s := (hd.const_mul V).sub (hasDerivAt_id' s)
  have hz : 0 ≤ derivWithin f (Icc 0 L) s := hm.derivWithin_nonneg
  rw [hh.hasDerivWithinAt.derivWithin hu] at hz
  linarith only [hz]

/-- On the interiors of the genuine middle graph arclength children,
the existing height budget excludes zero vertical velocity.
Endpoints are already separate marks in the native calendar. -/
theorem firstMode_native_middle_graph_height_derivative_pos
    {γ : ℝ → ℂ} {g : ℝ → ℝ} {L a b V s d : ℝ}
    (H : CauchyPhysicalGraphHeightBudget γ g L a b V)
    (hs : s ∈ Ioo 0 L)
    (hd : HasDerivAt (fun t => (γ t).im) d s) :
    0 < d := by
  have h := firstMode_native_height_derivative_lower (fun t => (γ t).im) hs hd H.between
  by_contra! hbad
  have hneg := mul_nonpos_of_nonneg_of_nonpos H.speed_pos.le hbad
  linarith only [h,hneg]

end
end Nuttall.DeficitII
