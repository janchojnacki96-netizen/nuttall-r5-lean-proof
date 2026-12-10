import Nuttall.DeficitIAiryColumnPhases
import Nuttall.DeficitIAiryPhysicalModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open scoped Matrix.Norms.Operator

noncomputable section

/-- The active scalar argument of each column. -/
def d7ColumnArgument
    (S : Sector) (second : Bool) (z : ℂ) : ℂ :=
  omega^(d7PhaseColumn S second).rotation * z

def d7Error0
    (S : Sector) (second : Bool) (z : ℂ) : ℂ :=
  principalRelativeR0 (d7ColumnArgument S second z)

def d7Error1
    (S : Sector) (second : Bool) (z : ℂ) : ℂ :=
  principalRelativeR1 (d7ColumnArgument S second z)

def d7Scale : ℂ :=
  1 / (Real.sqrt 2 : ℂ)

/-- The exponential is kept on the right of
the normalized matrix. -/
def d7ColumnExp
    (z : ℂ) (θ : ℝ) (second : Bool) : ℂ :=
  Complex.exp
    (-(2 / 3 : ℂ) *
      ((if second then (-1 : ℂ) else 1) *
        d7PolarPower ‖z‖ θ (3/2)))

def d7Left (z : ℂ) (θ : ℝ) : Mat :=
  Matrix.diagonal
    ![d7PolarPower ‖z‖ θ (-(1/4)),
      d7PolarPower ‖z‖ θ (1/4)]

def d7Right (z : ℂ) (θ : ℝ) : Mat :=
  Matrix.diagonal
    ![d7ColumnExp z θ false,
      d7ColumnExp z θ true]

def d7Constant : Mat :=
  !![d7Scale, d7Scale*Complex.I;
     d7Scale*Complex.I, d7Scale]

def d7B0 (z : ℂ) (θ : ℝ) : Mat :=
  d7Left z θ * d7Constant

/-- The normalized matrix with the four
actual scalar errors, before multiplication
by the inverse constant matrix. -/
def d7Normalized (S : Sector) (z : ℂ) : Mat :=
  !![
    d7Scale*(1+d7Error0 S false z),
    d7Scale*Complex.I*(1+d7Error0 S true z);

    d7Scale*Complex.I*(1+d7Error1 S false z),
    d7Scale*(1+d7Error1 S true z)
  ]

/-- The actual right relative matrix remainder.
This is C⁻¹(Cε-C), not the raw scalar errors. -/
def d7Remainder (S : Sector) (z : ℂ) : Mat :=
  !![
    (d7Error0 S false z+d7Error1 S false z)/2,
    Complex.I *
      ((d7Error0 S true z-d7Error1 S true z)/2);

    Complex.I *
      ((d7Error1 S false z-d7Error0 S false z)/2),
    (d7Error0 S true z+d7Error1 S true z)/2
  ]

/-- Exact normalization of the physical column. -/
private theorem d7_scalar_normalization :
    (Real.sqrt (2*Real.pi) : ℂ) *
      (1 / (2*(Real.sqrt Real.pi : ℂ))) =
        d7Scale := by

  have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr Real.pi_pos).ne'

  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr
        (by norm_num : (0 : ℝ) < 2)).ne'

  have hsq : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,
      Real.sq_sqrt
        (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

  rw [Real.sqrt_mul
      (by norm_num : (0 : ℝ) ≤ 2),
    Complex.ofReal_mul]

  unfold d7Scale

  field_simp [hp, h2]
  rw [hsq]

/-- Signed column from the existing sector table. -/
def d7SignedColumn
    (S : Sector) (second : Bool) (z : ℂ) : Col :=
  (d7PhaseColumn S second).coeff •
    airyColumn AiVertical
      (d7PhaseColumn S second).rotation z

theorem d7_physical_columns
    (S : Sector) (z : ℂ) :
    physicalAiryMatrix z S =
      columns
        (d7SignedColumn S false z)
        (d7SignedColumn S true z) := by

  cases S <;>
    simp [physicalAiryMatrix, sectorMatrix,
      d7SignedColumn, d7PhaseColumn]

/-- Exact formula for either signed active column.
All angular phases and derivative signs are
taken from the previously verified modules. -/
theorem d7_signed_column_formula
    (S : Sector) (second : Bool)
    (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    d7SignedColumn S second z =

    ![
      d7PolarPower ‖z‖ θ (-(1/4)) *
        (d7Scale *
          (if second then Complex.I else 1)) *
        (1+d7Error0 S second z) *
        d7ColumnExp z θ second,

      d7PolarPower ‖z‖ θ (1/4) *
        (d7Scale *
          (if second then 1 else Complex.I)) *
        (1+d7Error1 S second z) *
        d7ColumnExp z θ second
    ] := by

  let c := d7PhaseColumn S second
  let w := omega^c.rotation*z

  have hj : d7UsesRotation S c.rotation :=
    d7_column_is_active S second

  have H : WideScalarAsymptotics w ‖z‖ :=
    d7_active_scalar_asymptotics
      S z hz θ hθ hpolar c.rotation hj

  have hn : ‖w‖ = ‖z‖ :=
    (d7_active_argument
      S z hz θ hθ hpolar c.rotation hj).2

  have hw : w ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hn]
    exact norm_ne_zero_iff.mpr hz

  have hq : w ^ (1/4 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hw)

  have hp : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr Real.pi_pos).ne'

  -- Exact phase identities from stage 21.
  have P :=
    d7_active_signed_powers
      S second z hz θ hθ hpolar

  have hpow3 :
      w ^ (3/2 : ℂ) =
        (if second then (-1 : ℂ) else 1) *
          d7PolarPower ‖z‖ θ (3/2) :=
    P.1

  have hpow0 :
      c.coeff * omega^c.rotation *
        w ^ (-(1/4 : ℂ)) =
        (if second then Complex.I else 1) *
          d7PolarPower ‖z‖ θ (-(1/4)) :=
    P.2.1

  have hpow1 :
      Complex.I * c.coeff *
        (omega^c.rotation)^2 *
        w ^ (1/4 : ℂ) =
        (if second then 1 else Complex.I) *
          d7PolarPower ‖z‖ θ (1/4) :=
    P.2.2

  have hE :
      Complex.exp
        (-(2/3 : ℂ)*w^(3/2 : ℂ)) =
        d7ColumnExp z θ second := by

    unfold d7ColumnExp
    rw [hpow3]

  -- Reuse the two scalar expansions.
  have hAi :
      AiVertical w =
        (1/(2*(Real.sqrt Real.pi : ℂ))) *
          w ^ (-(1/4 : ℂ)) *
          Complex.exp
            (-(2/3 : ℂ)*w^(3/2 : ℂ)) *
          (1+principalRelativeR0 w) := by

    rw [H.1.1]

    unfold principalAiLeading
    rw [Complex.cpow_neg]

    field_simp [hp, hq] <;> ring

  have hAi' :
      deriv AiVertical w =
        -(1/(2*(Real.sqrt Real.pi : ℂ))) *
          w ^ (1/4 : ℂ) *
          Complex.exp
            (-(2/3 : ℂ)*w^(3/2 : ℂ)) *
          (1+principalRelativeR1 w) := by

    rw [H.2.1]

    unfold principalAiDerivLeading
    ring

  -- Reuse the existing derivative of rotated.
  have hder :
      deriv (rotated AiVertical c.rotation) z =
        (omega^c.rotation)^2 *
          deriv AiVertical w :=
    (airy_rotated_hasDerivAt
      AiVertical AiVertical_entire
      c.rotation z).deriv

  funext i
  fin_cases i

  -- Upper row.
  · change
      c.coeff *
        ((Real.sqrt (2*Real.pi) : ℂ) *
          (omega^c.rotation * AiVertical w)) =
      d7PolarPower ‖z‖ θ (-(1/4)) *
        (d7Scale *
          (if second then Complex.I else 1)) *
        (1+principalRelativeR0 w) *
        d7ColumnExp z θ second

    rw [hAi, hE]

    calc
      _ =
        ((Real.sqrt (2*Real.pi) : ℂ) *
          (1/(2*(Real.sqrt Real.pi : ℂ)))) *
        (c.coeff*omega^c.rotation *
          w^(-(1/4 : ℂ))) *
        (1+principalRelativeR0 w) *
        d7ColumnExp z θ second := by ring

      _ = _ := by
        rw [d7_scalar_normalization, hpow0]
        ring

  -- Lower row: the two negative signs cancel.
  · change
      c.coeff *
        ((Real.sqrt (2*Real.pi) : ℂ) *
          (-Complex.I *
            deriv (rotated AiVertical c.rotation) z)) =
      d7PolarPower ‖z‖ θ (1/4) *
        (d7Scale *
          (if second then 1 else Complex.I)) *
        (1+principalRelativeR1 w) *
        d7ColumnExp z θ second

    rw [hder, hAi', hE]

    calc
      _ =
        ((Real.sqrt (2*Real.pi) : ℂ) *
          (1/(2*(Real.sqrt Real.pi : ℂ)))) *
        (Complex.I*c.coeff *
          (omega^c.rotation)^2 *
          w^(1/4 : ℂ)) *
        (1+principalRelativeR1 w) *
        d7ColumnExp z θ second := by ring

      _ = _ := by
        rw [d7_scalar_normalization, hpow1]
        ring

/-- Exact factorization with the two diagonal
matrices on their respective sides. -/
theorem d7_physical_factor
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    physicalAiryMatrix z S =
      d7Left z θ * d7Normalized S z *
        d7Right z θ := by

  rw [d7_physical_columns,
    d7_signed_column_formula
      S false z hz θ hθ hpolar,
    d7_signed_column_formula
      S true z hz θ hθ hpolar]

  apply Matrix.ext
  intro i j

  unfold d7Left d7Right

  rw [Matrix.mul_diagonal,
    Matrix.diagonal_mul]

  fin_cases i <;> fin_cases j <;>
    simp [columns, d7Normalized] <;> ring <;> simp

/-- Pure matrix algebra: Cε = C(1+R).
No diagonal factor is commuted through C. -/
theorem d7Normalized_eq
    (S : Sector) (z : ℂ) :
    d7Normalized S z =
      d7Constant * (1+d7Remainder S z) := by

  apply Matrix.ext
  intro i j

  fin_cases i <;> fin_cases j <;>
    simp [d7Normalized, d7Constant, d7Remainder,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;> ring

/-- The four errors retain their proven
wide-sector bounds at the original radius. -/
theorem d7_column_error_bounds
    (S : Sector) (second : Bool)
    (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    ‖d7Error0 S second z‖ ≤
      (5/4 : ℝ)/‖z‖^(3/2 : ℝ) ∧

    ‖d7Error1 S second z‖ ≤
      (11/4 : ℝ)/‖z‖^(3/2 : ℝ) := by

  have H :=
    d7_active_scalar_asymptotics
      S z hz θ hθ hpolar
      (d7PhaseColumn S second).rotation
      (d7_column_is_active S second)

  exact ⟨H.1.2, H.2.2⟩

/-- Every entry of the actual relative remainder
has the same explicit bound. -/
theorem d7Remainder_entry_bound
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ)
    (i j : Fin 2) :

    ‖d7Remainder S z i j‖ ≤
      2/‖z‖^(3/2 : ℝ) := by

  let d : ℝ := ‖z‖^(3/2 : ℝ)

  have hd : 0 < d :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

  have B (b : Bool) :=
    d7_column_error_bounds
      S b z hz θ hθ hpolar

  have hadd (x y : ℂ)
      (hx : ‖x‖ ≤ (5/4 : ℝ)/d)
      (hy : ‖y‖ ≤ (11/4 : ℝ)/d) :
      ‖(x+y)/(2 : ℂ)‖ ≤ 2/d := by

    rw [norm_div,
      show ‖(2 : ℂ)‖ = 2 by simp]

    calc
      _ ≤ (‖x‖+‖y‖)/2 :=
        div_le_div_of_nonneg_right
          (norm_add_le _ _) (by norm_num)

      _ ≤ ((5/4 : ℝ)/d + (11/4 : ℝ)/d)/2 :=
        div_le_div_of_nonneg_right (add_le_add hx hy) (by norm_num)
      _ = _ := by ring

  have hsub (x y : ℂ)
      (hx : ‖x‖ ≤ (5/4 : ℝ)/d)
      (hy : ‖y‖ ≤ (11/4 : ℝ)/d) :
      ‖(x-y)/(2 : ℂ)‖ ≤ 2/d := by

    simpa only [sub_eq_add_neg] using
      hadd x (-y) hx
        (by simpa only [norm_neg] using hy)

  fin_cases i <;> fin_cases j

  · exact hadd _ _ (B false).1 (B false).2

  · change ‖Complex.I *
        ((d7Error0 S true z-d7Error1 S true z)/2)‖
        ≤ 2/d

    rw [norm_mul, Complex.norm_I, one_mul]
    exact hsub _ _ (B true).1 (B true).2

  · change ‖Complex.I *
        ((d7Error1 S false z-d7Error0 S false z)/2)‖
        ≤ 2/d

    rw [norm_mul, Complex.norm_I, one_mul]

    have heq :
        (d7Error1 S false z-d7Error0 S false z)/2 =
          -((d7Error0 S false z-d7Error1 S false z)/2) :=
      by ring

    rw [heq, norm_neg]
    exact hsub _ _ (B false).1 (B false).2

  · exact hadd _ _ (B true).1 (B true).2

/-- Exact row-sum operator norm bound.
This is the norm used by endpoint matching. -/
theorem d7Remainder_norm_bound
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    ‖d7Remainder S z‖ ≤
      4/‖z‖^(3/2 : ℝ) := by

  let R := d7Remainder S z
  let d : ℝ := ‖z‖^(3/2 : ℝ)

  have hd : 0 < d :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

  let K : NNReal :=
    ⟨4/d, by positivity⟩

  have he (i j : Fin 2) :
      ‖R i j‖ ≤ 2/d :=
    d7Remainder_entry_bound
      S z hz θ hθ hpolar i j

  have H :
      (Finset.univ.sup
        (fun i : Fin 2 =>
          ∑ j : Fin 2, ‖R i j‖₊)) ≤ K := by

    apply Finset.sup_le
    intro i hi

    change
      ((∑ j : Fin 2, ‖R i j‖₊ : NNReal) : ℝ)
        ≤ 4/d

    rw [NNReal.coe_sum, Fin.sum_univ_two]

    change ‖R i 0‖+‖R i 1‖ ≤ 4/d

    calc
      _ ≤ 2/d + 2/d := add_le_add (he i 0) (he i 1)
      _ = _ := by ring

  rw [Matrix.linfty_opNorm_def]

  change
    ((Finset.univ.sup
      (fun i : Fin 2 =>
        ∑ j : Fin 2, ‖R i j‖₊) : NNReal) : ℝ)
      ≤ (K : ℝ)

  exact_mod_cast H

/-- Final sectorwise physical matrix expansion,
with exact branches and a quantitative remainder. -/
theorem physicalAiryMatrix_sector_asymptotics
    (S : Sector) (z : ℂ) (hz : z ≠ 0)
    (θ : ℝ) (hθ : d7SectorAngle S θ)
    (hpolar : z = (‖z‖ : ℂ)*d7Phase θ) :

    (physicalAiryMatrix z S =
      d7B0 z θ * (1+d7Remainder S z) *
        d7Right z θ) ∧

    ‖d7Remainder S z‖ ≤
      4/‖z‖^(3/2 : ℝ) := by

  constructor

  · rw [d7_physical_factor
      S z hz θ hθ hpolar,
      d7Normalized_eq]

    unfold d7B0
    simp only [mul_assoc]

  · exact d7Remainder_norm_bound
      S z hz θ hθ hpolar

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_signed_column_formula
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_physical_factor
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Normalized_eq
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Remainder_entry_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Remainder_norm_bound
#print axioms Nuttall.DeficitI.Airy.Saddle.physicalAiryMatrix_sector_asymptotics

