import Nuttall.DeficitIAirySectorAsymptotics
import Nuttall.DeficitIEndpointMatching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open scoped Matrix.Norms.Operator

noncomputable section

/-- Opposite polar powers cancel, including
both angular boundary values of the negative ray. -/
theorem d7PolarPower_mul_opposite
    (r θ α : ℝ) (hr : 0 < r) :
    d7PolarPower r θ (-α) *
      d7PolarPower r θ α = 1 := by

  have hrp : r^(-α) * r^α = 1 := by
    rw [← Real.rpow_add hr,
      neg_add_cancel, Real.rpow_zero]

  have hphase :
      d7Phase (θ*(-α)) *
        d7Phase (θ*α) = 1 := by

    unfold d7Phase

    rw [← Complex.exp_add]

    have heq :
        ((θ*(-α) : ℝ) : ℂ)*Complex.I +
          ((θ*α : ℝ) : ℂ)*Complex.I = 0 := by

      simp only [Complex.ofReal_mul,
        Complex.ofReal_neg] <;> ring

    rw [heq, Complex.exp_zero]

  unfold d7PolarPower

  calc
    _ =
      Complex.ofReal (r^(-α)*r^α) *
        (d7Phase (θ*(-α)) *
          d7Phase (θ*α)) := by

      rw [Complex.ofReal_mul]
      ring

    _ = _ := by
      rw [hrp, hphase,
        Complex.ofReal_one, mul_one]

/-- The two exponential factors are exact
multiplicative inverses, independently of
the size of their real parts. -/
theorem d7ColumnExp_mul_opposite
    (z : ℂ) (θ : ℝ) :
    d7ColumnExp z θ false *
      d7ColumnExp z θ true = 1 := by

  let p := d7PolarPower ‖z‖ θ (3/2)

  change
    Complex.exp (-(2/3 : ℂ)*(1*p)) *
      Complex.exp (-(2/3 : ℂ)*((-1)*p)) = 1

  rw [← Complex.exp_add]

  rw [show
      -(2/3 : ℂ)*(1*p) +
        -(2/3 : ℂ)*((-1)*p) = 0 by ring,
      Complex.exp_zero]

/-- A diagonal matrix with reciprocal entries
has an explicit two-sided inverse. -/
private def d7PairDiagonalUnit
    (a b : ℂ) (h : a*b = 1) : Matˣ where

  val := Matrix.diagonal ![a,b]

  inv := Matrix.diagonal ![b,a]

  val_inv := by
    have h' : b*a = 1 := by
      rw [mul_comm, h]

    rw [Matrix.diagonal_mul_diagonal]

    apply Matrix.ext
    intro i j

    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply,
        Matrix.one_apply, h, h']

  inv_val := by
    have h' : b*a = 1 := by
      rw [mul_comm, h]

    rw [Matrix.diagonal_mul_diagonal]

    apply Matrix.ext
    intro i j

    fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal_apply,
        Matrix.one_apply, h, h']

/-- Inverse of the left polar factor. -/
def d7LeftInverse (z : ℂ) (θ : ℝ) : Mat :=
  Matrix.diagonal
    ![d7PolarPower ‖z‖ θ (1/4),
      d7PolarPower ‖z‖ θ (-(1/4))]

def d7LeftUnit
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) : Matˣ :=
  d7PairDiagonalUnit
    (d7PolarPower ‖z‖ θ (-(1/4)))
    (d7PolarPower ‖z‖ θ (1/4))
    (d7PolarPower_mul_opposite
      ‖z‖ θ (1/4) (norm_pos_iff.mpr hz))

@[simp]
theorem d7LeftUnit_val
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) :
    (d7LeftUnit z θ hz : Mat) =
      d7Left z θ :=
  rfl

@[simp]
theorem d7LeftUnit_inv
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) :
    (↑((d7LeftUnit z θ hz)⁻¹) : Mat) =
      d7LeftInverse z θ :=
  rfl

/-- The inverse of the constant Airy matrix. -/
def d7ConstantInverse : Mat :=
  !![
    d7Scale, -(d7Scale*Complex.I);
    -(d7Scale*Complex.I), d7Scale
  ]

private theorem d7Scale_sq :
    d7Scale^2 = (1/2 : ℂ) := by

  have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,
      Real.sq_sqrt
        (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

  unfold d7Scale

  rw [div_pow, one_pow, h2]

private theorem d7Constant_inverse_pair :
    d7Constant * d7ConstantInverse = 1 ∧
    d7ConstantInverse * d7Constant = 1 := by

  constructor

  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [
        d7Constant, d7ConstantInverse,
        Matrix.mul_apply, Fin.sum_univ_two
      ] <;>
      ring_nf <;>
      simp only [Complex.I_sq, d7Scale_sq] <;>
      norm_num <;> ring

def d7ConstantUnit : Matˣ where
  val := d7Constant
  inv := d7ConstantInverse
  val_inv := d7Constant_inverse_pair.1
  inv_val := d7Constant_inverse_pair.2

/-- B₀⁻¹ = C⁻¹ D_L⁻¹.
The reversed order is essential. -/
def d7B0Inverse (z : ℂ) (θ : ℝ) : Mat :=
  d7ConstantInverse * d7LeftInverse z θ

def d7B0Unit
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) : Matˣ :=
  d7LeftUnit z θ hz * d7ConstantUnit

@[simp]
theorem d7B0Unit_val
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) :
    (d7B0Unit z θ hz : Mat) =
      d7B0 z θ :=
  rfl

@[simp]
theorem d7B0Unit_inv
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) :
    (↑((d7B0Unit z θ hz)⁻¹) : Mat) =
      d7B0Inverse z θ :=
  rfl

/-- T⁻¹ is obtained by swapping the two
reciprocal exponential factors. -/
def d7RightInverse (z : ℂ) (θ : ℝ) : Mat :=
  Matrix.diagonal
    ![d7ColumnExp z θ true,
      d7ColumnExp z θ false]

def d7RightUnit (z : ℂ) (θ : ℝ) : Matˣ :=
  d7PairDiagonalUnit
    (d7ColumnExp z θ false)
    (d7ColumnExp z θ true)
    (d7ColumnExp_mul_opposite z θ)

@[simp]
theorem d7RightUnit_val
    (z : ℂ) (θ : ℝ) :
    (d7RightUnit z θ : Mat) =
      d7Right z θ :=
  rfl

@[simp]
theorem d7RightUnit_inv
    (z : ℂ) (θ : ℝ) :
    (↑((d7RightUnit z θ)⁻¹) : Mat) =
      d7RightInverse z θ :=
  rfl

/-- Export the exact physical factorization
in the unit-valued matching interface. -/
theorem d7_physical_unit_factor
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    physicalAiryMatrix z S =
      (d7B0Unit z θ hz : Mat) *
        (1+d7Remainder S z) *
          (d7RightUnit z θ : Mat) := by

  simpa only [d7B0Unit_val, d7RightUnit_val] using
    (physicalAiryMatrix_sector_asymptotics
      S z hz θ hθ hpolar).1

/-- Concrete auxiliary-ray physical parametrix.
Every inverse is explicitly defined. -/
def d7PhysicalParametrix
    (N F : Matˣ) (S : Sector)
    (z : ℂ) (θ : ℝ) : Mat :=

  (N : Mat) * (F : Mat) *
    d7B0Inverse z θ *
    physicalAiryMatrix z S *
    d7RightInverse z θ *
    (↑F⁻¹ : Mat)

theorem d7PhysicalParametrix_eq_units
    (N F : Matˣ) (S : Sector)
    (z : ℂ) (θ : ℝ) (hz : z ≠ 0) :

    d7PhysicalParametrix N F S z θ =
      parametrix N F
        (d7B0Unit z θ hz)
        (d7RightUnit z θ)
        (physicalAiryMatrix z S) :=
  rfl

/-- Exact cancellation before taking norms. -/
theorem d7_physical_matching_identity
    (N F : Matˣ) (S : Sector)
    (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    d7PhysicalParametrix N F S z θ *
      (↑N⁻¹ : Mat) - 1 =

    (N : Mat) *
      ((F : Mat)*d7Remainder S z*
        (↑F⁻¹ : Mat)) *
      (↑N⁻¹ : Mat) := by

  rw [d7PhysicalParametrix_eq_units
    N F S z θ hz]

  exact matching_identity
    N F
    (d7B0Unit z θ hz)
    (d7RightUnit z θ)
    (physicalAiryMatrix z S)
    (d7Remainder S z)
    (d7_physical_unit_factor
      S z hz θ hθ hpolar)

/-- Operator bound before imposing any
endpoint-circle scaling. -/
theorem d7_physical_operator_bound
    (N F : Matˣ) (S : Sector)
    (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    ‖d7PhysicalParametrix N F S z θ *
      (↑N⁻¹ : Mat) - 1‖ ≤

    ‖(N : Mat)‖ *
      (‖(F : Mat)‖ *
        (4/‖z‖^(3/2 : ℝ)) *
        ‖(↑F⁻¹ : Mat)‖) *
      ‖(↑N⁻¹ : Mat)‖ := by

  have hR :=
    d7Remainder_norm_bound
      S z hz θ hθ hpolar

  have hthree (X Y Z : Mat) :
      ‖X*Y*Z‖ ≤ ‖X‖*‖Y‖*‖Z‖ :=

    (Matrix.linfty_opNorm_mul (X*Y) Z).trans
      (mul_le_mul_of_nonneg_right
        (Matrix.linfty_opNorm_mul X Y)
        (norm_nonneg Z))

  have hinner :
      ‖(F : Mat)*d7Remainder S z*
        (↑F⁻¹ : Mat)‖ ≤

      ‖(F : Mat)‖ *
        (4/‖z‖^(3/2 : ℝ)) *
        ‖(↑F⁻¹ : Mat)‖ :=

    (hthree
      (F : Mat)
      (d7Remainder S z)
      (↑F⁻¹ : Mat)).trans

      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          hR (norm_nonneg (F : Mat)))
        (norm_nonneg (↑F⁻¹ : Mat)))

  rw [d7_physical_matching_identity
    N F S z hz θ hθ hpolar]

  exact
    (hthree
      (N : Mat)
      ((F : Mat)*d7Remainder S z*
        (↑F⁻¹ : Mat))
      (↑N⁻¹ : Mat)).trans

      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          hinner (norm_nonneg (N : Mat)))
        (norm_nonneg (↑N⁻¹ : Mat)))

/-- Nonvanishing follows from the actual
scaling identity and the lower chart bound.
No independent nonvanishing hypothesis
is needed in the final endpoint theorem. -/
theorem d7_scaled_point_ne_zero
    {q ρ c : ℝ} {l z : ℂ}
    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hc : 0 < c)
    (hl : c*ρ ≤ ‖l‖)
    (hscale :
      z = ((q^(2/3 : ℝ) : ℝ) : ℂ)*l) :
    z ≠ 0 := by

  have hlpos : 0 < ‖l‖ :=
    (mul_pos hc hρ).trans_le hl

  have hqpow :
      ((q^(2/3 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hq _).ne'

  rw [hscale]

  exact mul_ne_zero hqpow
    (norm_pos_iff.mp hlpos)

/-- Physical auxiliary-ray endpoint matching.

All geometric and outer-model requirements
are explicit. The Airy remainder constant is 4. -/
theorem d7_physical_endpoint_matching_bound
    (N F : Matˣ) (S : Sector)
    (z : ℂ) (θ : ℝ)

    {q ρ c K W : ℝ}
    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hc : 0 < c)

    {l : ℂ}
    (hscale :
      z = ((q^(2/3 : ℝ) : ℝ) : ℂ)*l)
    (hl : c*ρ ≤ ‖l‖)

    (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ)

    (hN :
      ‖(N : Mat)‖ ≤ K/ρ^(1/4 : ℝ))
    (hNi :
      ‖(↑N⁻¹ : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hF : ‖(F : Mat)‖ ≤ W)
    (hFi : ‖(↑F⁻¹ : Mat)‖ ≤ W) :

    ‖d7PhysicalParametrix N F S z θ *
      (↑N⁻¹ : Mat) - 1‖ ≤

    (K^2*W^2*4/c^(3/2 : ℝ)) /
      (q*ρ^2) := by

  have hz :=
    d7_scaled_point_ne_zero
      hq hρ hc hl hscale

  have hA :=
    d7_physical_unit_factor
      S z hz θ hθ hpolar

  have hR :
      ‖d7Remainder S z‖ ≤
        (4 : ℝ) /
          ‖((q^(2/3 : ℝ) : ℝ) : ℂ)*l‖
            ^(3/2 : ℝ) := by

    calc
      _ ≤ 4/‖z‖^(3/2 : ℝ) :=
        d7Remainder_norm_bound
          S z hz θ hθ hpolar

      _ = _ := by rw [hscale]

  rw [d7PhysicalParametrix_eq_units
    N F S z θ hz]

  exact endpoint_matching_bound
    N F
    (d7B0Unit z θ hz)
    (d7RightUnit z θ)
    (physicalAiryMatrix z S)
    (d7Remainder S z)
    hA
    (q := q) (ρ := ρ) (c := c)
    (C := 4) (K := K) (W := W)
    hq hρ hc (by norm_num)
    (l := l)
    hl hR hN hNi hF hFi

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7PolarPower_mul_opposite
#print axioms Nuttall.DeficitI.Airy.Saddle.d7B0Unit
#print axioms Nuttall.DeficitI.Airy.Saddle.d7RightUnit
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_physical_unit_factor
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_physical_matching_identity
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_physical_operator_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_physical_endpoint_matching_bound

