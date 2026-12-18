import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitI.EndpointChart

theorem chart_bilipschitz_of_deriv_close
    {S : Set ℂ} {f f' : ℂ → ℂ}
    {L : ℂ} {δ : ℝ}
    (hS : Convex ℝ S)
    (hd : ∀ z ∈ S, HasDerivAt f (f' z) z)
    (hb : ∀ z ∈ S, ‖f' z - L‖ ≤ δ)
    {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    (‖L‖ - δ) * ‖y - x‖ ≤ ‖f y - f x‖ ∧
    ‖f y - f x‖ ≤ (‖L‖ + δ) * ‖y - x‖ := by
  let g : ℂ → ℂ := fun z => f z - L * z
  have hg : ∀ z ∈ S,
      HasDerivWithinAt g (f' z - L) S z := by
    intro z hz
    have hl : HasDerivAt
        (fun w : ℂ => L * w) L z := by
      have hId : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id' z
      simpa only [zero_mul, one_mul, zero_add, mul_one] using
        (hasDerivAt_const z L).fun_mul hId
    exact ((hd z hz).sub hl).hasDerivWithinAt

  have he :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hg hb hS hx hy

  let d := f y - f x
  let v := L * (y - x)
  have herr : ‖d - v‖ ≤ δ * ‖y - x‖ := by
    change ‖f y - f x - L * (y - x)‖ ≤ _
    rw [show f y - f x - L * (y - x) =
        f y - L * y - (f x - L * x) by ring]
    exact he

  have hlow : ‖v‖ ≤ ‖d‖ + ‖d - v‖ := calc
    ‖v‖ = ‖d - (d - v)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _

  have hup : ‖d‖ ≤ ‖d - v‖ + ‖v‖ := calc
    ‖d‖ = ‖(d - v) + v‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _

  have hv : ‖v‖ = ‖L‖ * ‖y - x‖ :=
    norm_mul _ _

  rw [hv] at hlow hup
  change (‖L‖ - δ) * ‖y - x‖ ≤ ‖d‖ ∧
    ‖d‖ ≤ (‖L‖ + δ) * ‖y - x‖
  constructor <;> nlinarith only [hlow, hup, herr]


end Nuttall.DeficitI.EndpointChart

