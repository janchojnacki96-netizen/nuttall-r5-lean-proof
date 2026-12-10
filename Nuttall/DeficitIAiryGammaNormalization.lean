import Nuttall.DeficitIAiryWronskian
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

namespace Nuttall.DeficitI.Airy

noncomputable section

theorem gamma_thirds_product :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) =
      2 * Real.pi / Real.sqrt 3 := by

  have H :=
    Real.Gamma_mul_Gamma_one_sub (1 / 3)

  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3) =
      Real.pi / 3 by ring,
    Real.sin_pi_div_three] at H

  have hs : Real.sqrt 3 ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

  calc
    _ = Real.pi / (Real.sqrt 3 / 2) := H
    _ = _ := by field_simp [hs] <;> ring

/-- Gamma reflection supplies the initial product,
once both initial values have been established. -/
theorem airy_initial_product_of_gamma_values
    (f : ℂ → ℂ)
    (h0 : f 0 =
      1 / (↑((3 : ℝ)^(2 / 3 : ℝ) *
        Real.Gamma (2 / 3)) : ℂ))
    (h1 : deriv f 0 =
      -1 / (↑((3 : ℝ)^(1 / 3 : ℝ) *
        Real.Gamma (1 / 3)) : ℂ)) :
    f 0 * deriv f 0 =
      -1 / (2 * (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)) := by

  let A : ℝ :=
    (3 : ℝ)^(2 / 3 : ℝ) * Real.Gamma (2 / 3)
  let B : ℝ :=
    (3 : ℝ)^(1 / 3 : ℝ) * Real.Gamma (1 / 3)

  change f 0 = 1 / (A : ℂ) at h0
  change deriv f 0 = -1 / (B : ℂ) at h1

  have hp :
      (3 : ℝ)^(2 / 3 : ℝ) *
        (3 : ℝ)^(1 / 3 : ℝ) = 3 := by
    rw [← Real.rpow_add
          (show 0 < (3 : ℝ) by norm_num),
      show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
      Real.rpow_one]

  have hs : Real.sqrt 3 ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

  have hab : A * B = 2 * Real.pi * Real.sqrt 3 := calc
    A * B =
        ((3 : ℝ)^(2 / 3 : ℝ) *
          (3 : ℝ)^(1 / 3 : ℝ)) *
        (Real.Gamma (1 / 3) *
          Real.Gamma (2 / 3)) := by
      unfold A B
      ring
    _ = 3 * (2 * Real.pi / Real.sqrt 3) := by
      rw [hp, gamma_thirds_product]
    _ = (Real.sqrt 3)^2 *
          (2 * Real.pi / Real.sqrt 3) := by
      rw [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    _ = _ := by field_simp [hs] <;> ring

  calc
    f 0 * deriv f 0 =
        (1 / (A : ℂ)) * (-1 / (B : ℂ)) := by
      rw [h0, h1]
    _ = -1 / ((A : ℂ) * (B : ℂ)) := by
      rw [div_mul_div_comm, one_mul]
    _ = _ := by
      rw [← Complex.ofReal_mul, hab] <;>
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

end

end Nuttall.DeficitI.Airy

