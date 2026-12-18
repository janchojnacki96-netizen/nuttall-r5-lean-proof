import Nuttall.DeficitIJumpAlgebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Nuttall.DeficitI.OuterModel

open Nuttall.DeficitI.JumpAlgebra
open scoped Matrix

noncomputable section

def outerBasis : Mat2 :=
  !![1, 1; Complex.I, -Complex.I]

def outerBasisInv : Mat2 :=
  !![((1 / 2 : ℝ) : ℂ),
      -Complex.I * ((1 / 2 : ℝ) : ℂ);
     ((1 / 2 : ℝ) : ℂ),
      Complex.I * ((1 / 2 : ℝ) : ℂ)]

theorem basis_inverse :
    outerBasis * outerBasisInv = 1 ∧
    outerBasisInv * outerBasis = 1 := by
  constructor <;>
    simp only [outerBasis, outerBasisInv,
      Matrix.mul_fin_two, Matrix.one_fin_two] <;>
    apply Matrix.ext <;>
    intro i j <;>
    fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im]

def outer0 (g : ℂ) : Mat2 :=
  outerBasis * gaugeInv g * outerBasisInv

private theorem inv_product (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    x⁻¹ * y⁻¹ = (x * y)⁻¹ := by
  field_simp [hx, hy] <;> ring

private theorem diagonal_mul (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    gaugeInv x * gaugeInv y =
      gaugeInv (x * y) := by
  simp [gaugeInv, Matrix.mul_fin_two,
    inv_product x y hx hy]

theorem outer0_mul (x y : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    outer0 x * outer0 y = outer0 (x * y) := by
  unfold outer0
  calc
    _ = outerBasis *
        (gaugeInv x * (outerBasisInv * outerBasis) *
          gaugeInv y) * outerBasisInv := by
      simp only [mul_assoc]
    _ = _ := by
      rw [basis_inverse.2, mul_one,
        diagonal_mul x y hx hy]

theorem outer0_one : outer0 1 = 1 := by
  have H : gaugeInv (1 : ℂ) = 1 := by
    simp [gaugeInv, Matrix.one_fin_two]
  rw [outer0, H, mul_one, basis_inverse.1]

theorem outer0_inverse (g : ℂ) (hg : g ≠ 0) :
    outer0 g * outer0 g⁻¹ = 1 ∧
    outer0 g⁻¹ * outer0 g = 1 := by
  constructor
  · rw [outer0_mul g g⁻¹ hg (inv_ne_zero hg),
      mul_inv_cancel₀ hg, outer0_one]
  · rw [outer0_mul g⁻¹ g (inv_ne_zero hg) hg,
      inv_mul_cancel₀ hg, outer0_one]

theorem outer0_det (g : ℂ) (hg : g ≠ 0) :
    (outer0 g).det = 1 := by
  have hB := congrArg (fun M : Mat2 => M.det)
    basis_inverse.1
  rw [Matrix.det_mul, Matrix.det_one] at hB
  have hd : (gaugeInv g).det = 1 := by
    simp [gaugeInv, Matrix.det_fin_two_of, hg]
  unfold outer0
  rw [Matrix.det_mul, Matrix.det_mul,
    hd, mul_one, hB]

theorem basis_diagonalizes :
    outerBasis * gaugeInv Complex.I =
      core 1 * outerBasis := by
  simp [outerBasis, gaugeInv, core,
    Matrix.mul_fin_two, Complex.inv_I,
    Complex.I_mul_I]

theorem outer0_I : outer0 Complex.I = core 1 := by
  unfold outer0
  rw [basis_diagonalizes, mul_assoc,
    basis_inverse.1, mul_one]

theorem outer0_jump {gm gp : ℂ}
    (hm : gm ≠ 0)
    (hj : gp = Complex.I * gm) :
    outer0 gp = outer0 gm * core 1 := by
  rw [hj, mul_comm Complex.I gm,
    ← outer0_mul gm Complex.I hm
      Complex.I_ne_zero, outer0_I]

/-- Algebraic outer-model certificate.
The fourth-root boundary relation is an explicit
hypothesis, not a theorem about an actual contour. -/
theorem outer0_spec {gm gp : ℂ}
    (hm : gm ≠ 0)
    (hj : gp = Complex.I * gm) :
    outer0 gm * outer0 gm⁻¹ = 1 ∧
    outer0 gm⁻¹ * outer0 gm = 1 ∧
    (outer0 gm).det = 1 ∧
    (outer0 gp).det = 1 ∧
    outer0 gp = outer0 gm * core 1 := by
  have hp : gp ≠ 0 := by
    rw [hj]
    exact mul_ne_zero Complex.I_ne_zero hm
  exact ⟨(outer0_inverse gm hm).1,
    (outer0_inverse gm hm).2,
    outer0_det gm hm, outer0_det gp hp,
    outer0_jump hm hj⟩

def outerModel (dinf g d : ℂ) : Mat2 :=
  gaugeInv dinf * outer0 g * gauge d

def outerModelInv (dinf g d : ℂ) : Mat2 :=
  gaugeInv d * outer0 g⁻¹ * gauge dinf

theorem outerModel_det (dinf g d : ℂ)
    (hi : dinf ≠ 0) (hg : g ≠ 0)
    (hd : d ≠ 0) :
    (outerModel dinf g d).det = 1 := by
  unfold outerModel
  rw [Matrix.det_mul, Matrix.det_mul,
    outer0_det g hg]
  simp [gaugeInv, gauge,
    Matrix.det_fin_two_of, hi, hd]

theorem outerModel_inverse (dinf g d : ℂ)
    (hi : dinf ≠ 0) (hg : g ≠ 0)
    (hd : d ≠ 0) :
    outerModel dinf g d *
      outerModelInv dinf g d = 1 ∧
    outerModelInv dinf g d *
      outerModel dinf g d = 1 := by
  unfold outerModel outerModelInv
  constructor
  · calc
      _ = gaugeInv dinf *
          (outer0 g * (gauge d * gaugeInv d) *
            outer0 g⁻¹) * gauge dinf := by
        simp only [mul_assoc]
      _ = 1 := by
        rw [(gauge_inverse d hd).1, mul_one,
          (outer0_inverse g hg).1, mul_one,
          (gauge_inverse dinf hi).2]
  · calc
      _ = gaugeInv d *
          (outer0 g⁻¹ *
            (gauge dinf * gaugeInv dinf) *
            outer0 g) * gauge d := by
        simp only [mul_assoc]
      _ = 1 := by
        rw [(gauge_inverse dinf hi).1, mul_one,
          (outer0_inverse g hg).2, mul_one,
          (gauge_inverse d hd).2]

theorem weighted_core_transport (dm dp f : ℂ)
    (hm : dm ≠ 0) (hp : dp ≠ 0)
    (hf : dm * dp = f) :
    gaugeInv dm * core 1 * gauge dp = core f := by
  rw [← hf]
  simp [gaugeInv, core, gauge,
    Matrix.mul_fin_two,
    inv_product dm dp hm hp]

theorem outerModel_jump
    {dinf gm gp dm dp f : ℂ}
    (hg : gm ≠ 0)
    (hj : gp = Complex.I * gm)
    (hm : dm ≠ 0) (hp : dp ≠ 0)
    (hf : dm * dp = f) :
    outerModel dinf gp dp =
      outerModel dinf gm dm * core f := by
  unfold outerModel
  rw [outer0_jump hg hj]
  calc
    _ = (gaugeInv dinf * outer0 gm * gauge dm) *
        (gaugeInv dm * core 1 * gauge dp) := by
      symm
      calc
        _ = gaugeInv dinf *
            (outer0 gm * (gauge dm * gaugeInv dm) *
              core 1) * gauge dp := by
          simp only [mul_assoc]
        _ = _ := by
          rw [(gauge_inverse dm hm).1, mul_one]
    _ = _ := by
      rw [weighted_core_transport dm dp f hm hp hf]


end

end Nuttall.DeficitI.OuterModel
