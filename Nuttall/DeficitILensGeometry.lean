import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Nuttall.DeficitI.LensGeometry

open Set

/-- Lower bound for the real part of T * M. -/
theorem phase_product_re_lower
    {T M : ℂ} {α β : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hT : α ≤ T.re)
    (hM : β ≤ M.re)
    (hI : T.im * M.im ≤ 0) :
    α * β ≤ (T * M).re := by
  rw [Complex.mul_re]
  have H := mul_le_mul hT hM hb (ha.trans hT)
  linarith only [H, hI]

/-- Quantitative growth on both sides of a zero.
The negative sign on the left represents the
change of sheet after moving the cut. -/
theorem middle_lens_phase_lower
    {F : ℝ → ℝ}
    {x hL hR m c ρ : ℝ}
    (hm : 0 ≤ m)
    (hc : 0 ≤ c)
    (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1)
    (hleft : c * ρ ≤ hL)
    (hright : c * ρ ≤ hR)
    (hz : F x = 0)
    (hcont : ContinuousOn F
      (Icc (x - hL) (x + hR)))
    (hd : DifferentiableOn ℝ F
      (interior (Icc (x - hL) (x + hR))))
    (hder : ∀ t ∈ interior
      (Icc (x - hL) (x + hR)),
      m ≤ deriv F t) :
    m * (c * ρ ^ (3 / 2 : ℝ)) ≤ -F (x - hL) ∧
    m * (c * ρ ^ (3 / 2 : ℝ)) ≤ F (x + hR) := by
  have hL₀ : 0 ≤ hL :=
    (mul_nonneg hc hρ.le).trans hleft
  have hR₀ : 0 ≤ hR :=
    (mul_nonneg hc hρ.le).trans hright

  have hab : x - hL ≤ x + hR := by linarith

  have hx : x ∈ Icc (x - hL) (x + hR) :=
    ⟨by linarith, by linarith⟩

  have H :=
    (convex_Icc (x - hL) (x + hR)).mul_sub_le_image_sub_of_le_deriv
        hcont hd hder

  have HL := H (x - hL) ⟨le_rfl, hab⟩
    x hx (by linarith)

  have HR := H x hx
    (x + hR) ⟨hab, le_rfl⟩ (by linarith)

  rw [hz, zero_sub,
    show x - (x - hL) = hL by ring] at HL
  rw [hz, sub_zero,
    show x + hR - x = hR by ring] at HR

  have hp : ρ ^ (3 / 2 : ℝ) ≤ ρ :=
    Real.rpow_le_self_of_le_one
      hρ.le hρ₁ (by norm_num)

  have hs : c * ρ ^ (3 / 2 : ℝ) ≤ c * ρ :=
    mul_le_mul_of_nonneg_left hp hc

  exact ⟨
    (mul_le_mul_of_nonneg_left
      (hs.trans hleft) hm).trans HL,
    (mul_le_mul_of_nonneg_left
      (hs.trans hright) hm).trans HR⟩


end Nuttall.DeficitI.LensGeometry
