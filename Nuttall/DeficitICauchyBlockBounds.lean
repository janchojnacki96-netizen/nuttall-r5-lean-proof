module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Norm

/-! Schur's weight for the touching blocks of the contour in §9. -/

public section

namespace Nuttall.DeficitI

open MeasureTheory Real Set

/-- The exact common row and column weight on the full positive half-line.
Restriction to finite pieces or displacement by a nonnegative gap can only
decrease these positive integrals. -/
theorem integral_touchingSchurWeight {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), (√t)⁻¹ / (s + t)) = π * (√s)⁻¹ := by
  have atOne : (∫ t in Ioi (0 : ℝ), (√t)⁻¹ / (1 + t)) = π := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ ↦ (√t)⁻¹ / (1 + t))
      (show 0 < (2 : ℝ) by norm_num)]
    calc
      _ = ∫ x in Ioi (0 : ℝ), 2 * (1 + x ^ 2)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        have hx' : 0 < x := hx
        norm_num [Real.rpow_two, Real.sqrt_sq hx'.le, smul_eq_mul]
        field_simp
      _ = π := by rw [integral_const_mul, integral_Ioi_inv_one_add_sq]; simp; ring
  have scale := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ (√t)⁻¹ / (s + t)) 0 hs
  rw [mul_zero] at scale
  rw [← scale, ← integral_smul]
  calc
    _ = ∫ t in Ioi (0 : ℝ), (√s)⁻¹ * ((√t)⁻¹ / (1 + t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      dsimp only
      rw [smul_eq_mul, Real.sqrt_mul hs.le]
      field_simp
    _ = _ := by rw [integral_const_mul, atOne, mul_comm]

/-- The vertical rays run in opposite directions away from their endpoints.
The estimate is uniform even when the common horizontal coordinate and the
separation of the endpoints vary. -/
theorem oppositeRays_inv_dist_le {a b s t : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (ht : 0 < t) :
    ‖(⟨a, b + s⟩ : ℂ) - ⟨a, -b - t⟩‖⁻¹ ≤ (s + t)⁻¹ := by
  apply inv_anti₀ (by positivity)
  calc
    s + t ≤ ((⟨a, b + s⟩ : ℂ) - ⟨a, -b - t⟩).im := by simp; linarith
    _ ≤ _ := Complex.im_le_norm _

end Nuttall.DeficitI
