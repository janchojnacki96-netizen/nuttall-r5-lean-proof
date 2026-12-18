import Nuttall.DeficitIAiryExitShift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open scoped ComplexConjugate Matrix.Norms.Operator

noncomputable section

/-- Entrywise complex conjugation, not
conjugate transpose. -/
def d7EntryConj (A : Mat) : Mat :=
  A.map conj

theorem d7EntryConj_mul (A B : Mat) :
    d7EntryConj (A*B) =
      d7EntryConj A*d7EntryConj B := by

  exact Matrix.map_mul (f := conj)

theorem d7EntryConj_sub (A B : Mat) :
    d7EntryConj (A-B) =
      d7EntryConj A-d7EntryConj B := by

  apply Matrix.ext
  intro i j
  simp [d7EntryConj, Matrix.sub_apply]

theorem d7EntryConj_one :
    d7EntryConj (1 : Mat) = 1 := by

  apply Matrix.ext
  intro i j

  by_cases h : i = j <;>
    simp [d7EntryConj, Matrix.one_apply, h]

theorem d7EntryConj_det (A : Mat) :
    (d7EntryConj A).det = conj A.det := by

  simp only [Matrix.det_fin_two,
    d7EntryConj, Matrix.map_apply,
    map_sub, map_mul]

/-- Fixed gauge for the orientation convention.

false: physical labels restored by reversing
       the reflected contour orientation.

true:  the labels remain exchanged, and the
       extra diagonal sign gauge is used. -/
def d7ReflectionGauge (signed : Bool) : Mat :=
  if signed then !![1,0; 0,-1] else 1

theorem d7ReflectionGauge_sq (signed : Bool) :
    d7ReflectionGauge signed *
      d7ReflectionGauge signed = 1 := by

  cases signed <;>
    simp [d7ReflectionGauge,
      Matrix.mul_fin_two,
      Matrix.one_fin_two]

/-- Constant-gauge entrywise reflection. -/
def d7Reflection
    (signed : Bool) (A : Mat) : Mat :=
  d7ReflectionGauge signed *
    d7EntryConj A *
      d7ReflectionGauge signed

theorem d7Reflection_one (signed : Bool) :
    d7Reflection signed 1 = 1 := by

  simp only [d7Reflection, d7EntryConj_one,
    mul_one, d7ReflectionGauge_sq]

theorem d7Reflection_mul
    (signed : Bool) (A B : Mat) :
    d7Reflection signed (A*B) =
      d7Reflection signed A *
        d7Reflection signed B := by

  let D := d7ReflectionGauge signed

  unfold d7Reflection
  rw [d7EntryConj_mul]

  change
    D*(d7EntryConj A*d7EntryConj B)*D =
      (D*d7EntryConj A*D) *
        (D*d7EntryConj B*D)

  symm

  calc
    _ = D *
          (d7EntryConj A*(D*D)*
            d7EntryConj B)*D := by
      simp only [mul_assoc]

    _ = _ := by
      rw [show D*D = 1 from
        d7ReflectionGauge_sq signed,
        mul_one]

theorem d7Reflection_sub
    (signed : Bool) (A B : Mat) :
    d7Reflection signed (A-B) =
      d7Reflection signed A -
        d7Reflection signed B := by

  simp only [d7Reflection,
    d7EntryConj_sub, mul_sub, sub_mul]

theorem d7Reflection_det
    (signed : Bool) (A : Mat) :
    (d7Reflection signed A).det =
      conj A.det := by

  unfold d7Reflection

  rw [Matrix.det_mul, Matrix.det_mul,
    d7EntryConj_det]

  cases signed <;>
    simp [d7ReflectionGauge,
      Matrix.det_fin_two] <;> ring

theorem d7Reflection_det_one
    (signed : Bool) (A : Mat)
    (hA : A.det = 1) :
    (d7Reflection signed A).det = 1 := by

  rw [d7Reflection_det, hA, map_one]

/-- Reflection preserves the modulus of every
entry, including the optional diagonal signs. -/
theorem d7Reflection_entry_norm
    (signed : Bool) (A : Mat)
    (i j : Fin 2) :

    ‖d7Reflection signed A i j‖ =
      ‖A i j‖ := by

  cases signed

  · simp [d7Reflection, d7ReflectionGauge,
      d7EntryConj, Complex.norm_conj]

  · fin_cases i <;> fin_cases j <;>
      simp [d7Reflection, d7ReflectionGauge,
        d7EntryConj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply,
        Fin.sum_univ_two, Complex.norm_conj]

/-- Exact isometry in the row-sum operator norm.
No matrix norm comparison constant is lost. -/
theorem d7Reflection_norm
    (signed : Bool) (A : Mat) :
    ‖d7Reflection signed A‖ = ‖A‖ := by

  have he (i j : Fin 2) :
      ‖d7Reflection signed A i j‖₊ =
        ‖A i j‖₊ := by

    apply Subtype.ext
    exact d7Reflection_entry_norm signed A i j

  simp only [Matrix.linfty_opNorm_def, he]

/-- Transport an exact matrix unit together
with its inverse. -/
def d7ReflectionUnit
    (signed : Bool) (U : Matˣ) : Matˣ where

  val := d7Reflection signed (U : Mat)

  inv := d7Reflection signed (↑U⁻¹ : Mat)

  val_inv := by
    rw [← d7Reflection_mul,
      Units.mul_inv, d7Reflection_one]

  inv_val := by
    rw [← d7Reflection_mul,
      Units.inv_mul, d7Reflection_one]

@[simp]
theorem d7ReflectionUnit_val
    (signed : Bool) (U : Matˣ) :
    (d7ReflectionUnit signed U : Mat) =
      d7Reflection signed (U : Mat) :=
  rfl

@[simp]
theorem d7ReflectionUnit_inv
    (signed : Bool) (U : Matˣ) :
    (↑((d7ReflectionUnit signed U)⁻¹) : Mat) =
      d7Reflection signed (↑U⁻¹ : Mat) :=
  rfl

/-! Exact jump inversion and orientation. -/

/-- The three physical jump types, with
the actual scalar coefficient supplied. -/
def d7WeightedRayJump (ray : Ray) (v : ℂ) : Mat :=
  match ray with
  | .positive => d7ExitShear v
  | .upperOblique => !![1,0; v,1]
  | .lowerOblique => !![1,0; v,1]
  | .negative => d7WeightedCore v

def d7WeightedRayJumpInverse
    (ray : Ray) (v : ℂ) : Mat :=
  match ray with
  | .positive => d7ExitShear (-v)
  | .upperOblique => !![1,0; -v,1]
  | .lowerOblique => !![1,0; -v,1]
  | .negative => !![0,-v; v⁻¹,0]

/-- Actual inverse, including the antidiagonal
weighted jump. -/
theorem d7WeightedRayJump_inverse_pair
    (ray : Ray) (v : ℂ) (hv : v ≠ 0) :

    d7WeightedRayJump ray v *
      d7WeightedRayJumpInverse ray v = 1 ∧

    d7WeightedRayJumpInverse ray v *
      d7WeightedRayJump ray v = 1 := by

  cases ray

  · exact d7ExitShear_inverse v

  · constructor <;>
      simp [d7WeightedRayJump,
        d7WeightedRayJumpInverse,
        Matrix.mul_fin_two,
        Matrix.one_fin_two]

  · constructor <;>
      simp [d7WeightedRayJump,
        d7WeightedRayJumpInverse,
        d7WeightedCore,
        Matrix.mul_fin_two,
        Matrix.one_fin_two, hv]

  · constructor <;>
      simp [d7WeightedRayJump,
        d7WeightedRayJumpInverse,
        Matrix.mul_fin_two,
        Matrix.one_fin_two]

/-- Same-label conjugation and exchanged-label
inverse conjugation with the sign gauge.

Both produce the required physical jump with
the conjugated coefficient. -/
theorem d7_reflected_weighted_jump
    (ray : Ray) (v : ℂ) :

    (d7Reflection false
        (d7WeightedRayJump ray v) =
      d7WeightedRayJump ray (conj v)) ∧

    (d7Reflection true
        (d7WeightedRayJumpInverse ray v) =
      d7WeightedRayJump ray (conj v)) := by

  constructor <;>
    cases ray <;>
    apply Matrix.ext <;>
    intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [d7Reflection, d7ReflectionGauge,
      d7EntryConj, d7WeightedRayJump,
      d7WeightedRayJumpInverse,
      d7WeightedCore, d7ExitShear,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, Fin.sum_univ_two,
      Complex.conj_inv]

/-- Reflection with the original trace labels
restored by the physical orientation reversal. -/
theorem d7_lower_jump_same_labels
    (Pm Pp : Mat) (ray : Ray) (v : ℂ)
    (hP : Pp = Pm*d7WeightedRayJump ray v) :

    d7Reflection false Pp =
      d7Reflection false Pm *
        d7WeightedRayJump ray (conj v) := by

  rw [hP, d7Reflection_mul,
    (d7_reflected_weighted_jump ray v).1]

/-- If the plus and minus labels are exchanged,
the right jump must be inverted.

The statement is independent of analyticity. -/
theorem d7_reflection_jump_swap
    (signed : Bool)
    (Pm Pp J Ji : Mat)
    (hP : Pp = Pm*J)
    (hJi : J*Ji = 1) :

    d7Reflection signed Pm =
      d7Reflection signed Pp *
        d7Reflection signed Ji := by

  rw [← d7Reflection_mul, hP,
    mul_assoc, hJi, mul_one]

/-- Exchanged trace labels with the constant
sign gauge restore the physical weighted jump. -/
theorem d7_lower_jump_swapped_labels
    (Pm Pp : Mat)
    (ray : Ray) (v : ℂ)
    (hv : v ≠ 0)

    (hP : Pp = Pm*d7WeightedRayJump ray v) :

    d7Reflection true Pm =
      d7Reflection true Pp *
        d7WeightedRayJump ray (conj v) := by

  have H :=
    d7_reflection_jump_swap true
      Pm Pp
      (d7WeightedRayJump ray v)
      (d7WeightedRayJumpInverse ray v)
      hP
      (d7WeightedRayJump_inverse_pair
        ray v hv).1

  simpa only [
    (d7_reflected_weighted_jump ray v).2
  ] using H

/-! Reflection symmetry of the exponentials. -/

/-- A phase shift by an integer multiple of
2πilam disappears after exponentiation when
qlam is an integer.

The actual phase relation remains an input. -/
theorem d7_exp_reflection_integer_period
    (q lam : ℝ) (p n : ℤ)
    (φu φl : ℂ)

    (hp : q*lam = (p : ℝ))

    (hφ :
      φl = conj φu +
        (n : ℂ) *
          (2*(Real.pi : ℂ)*Complex.I) *
            (lam : ℂ)) :

    Complex.exp ((q : ℂ)*φl) =
      conj (Complex.exp ((q : ℂ)*φu)) := by

  have hpC :
      (q : ℂ)*(lam : ℂ) = (p : ℂ) := by
    exact_mod_cast hp

  have H :
      (q : ℂ)*φl =
        conj ((q : ℂ)*φu) +
          ((p*n : ℤ) : ℂ) *
            (2*(Real.pi : ℂ)*Complex.I) := by

    rw [hφ, map_mul, Complex.conj_ofReal,
      Int.cast_mul]

    calc
      _ = (q : ℂ)*conj φu +
            ((q : ℂ)*(lam : ℂ)) *
              (n : ℂ) *
                (2*(Real.pi : ℂ)*Complex.I) :=
        by ring

      _ = _ := by rw [hpC]

  rw [H, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I,
    mul_one, Complex.exp_conj]

/-- Exact symmetry of the physical upper
triangular coefficient. -/
theorem d7_exit_coefficient_reflection
    (q lam : ℝ) (p n : ℤ)
    (fu fl φu φl : ℂ)

    (hp : q*lam = (p : ℝ))
    (hf : fl = conj fu)

    (hφ :
      φl = conj φu +
        (n : ℂ) *
          (2*(Real.pi : ℂ)*Complex.I) *
            (lam : ℂ)) :

    d7ExitCoefficient fl φl q =
      conj (d7ExitCoefficient fu φu q) := by

  unfold d7ExitCoefficient

  rw [hf,
    d7_exp_reflection_integer_period
      q lam p n φu φl hp hφ,
    map_mul]

/-- The exit correction itself commutes with
physical reflection. -/
theorem d7_reflect_exit_shift
    (inside : Bool) (P : Mat) (v : ℂ) :

    d7Reflection false (d7ShiftExit inside P v) =
      d7ShiftExit inside
        (d7Reflection false P) (conj v) := by

  have hU :
      d7Reflection false (d7ExitShear v) =
        d7ExitShear (conj v) :=
    (d7_reflected_weighted_jump
      Ray.positive v).1

  cases inside <;>
    simp [d7ShiftExit, d7Reflection_mul, hU]

/-! Transfer the complete upper matching bound. -/

/-- Exact equality of upper and lower matching
errors, including the inverse outer model.

The identification of the physical lower
outer model is an explicit hypothesis. -/
theorem d7_lower_matching_norm
    (signed : Bool)
    (Nu Nl : Matˣ)
    (Pu Pl : Mat)

    (hN :
      (Nl : Mat) =
        d7Reflection signed (Nu : Mat))

    (hP :
      Pl = d7Reflection signed Pu) :

    ‖Pl*(↑Nl⁻¹ : Mat)-1‖ =
      ‖Pu*(↑Nu⁻¹ : Mat)-1‖ := by

  have hNu :
      Nl = d7ReflectionUnit signed Nu :=
    Units.ext hN

  rw [hP, hNu, d7ReflectionUnit_inv]

  calc
    _ = ‖d7Reflection signed
          (Pu*(↑Nu⁻¹ : Mat)-1)‖ := by

      rw [d7Reflection_sub,
        d7Reflection_mul,
        d7Reflection_one]

    _ = _ :=
      d7Reflection_norm signed _

/-- Every established upper matching bound
transfers with precisely the same constant. -/
theorem d7_lower_matching_bound
    (signed : Bool)
    (Nu Nl : Matˣ)
    (Pu Pl : Mat)
    (δ : ℝ)

    (hN :
      (Nl : Mat) =
        d7Reflection signed (Nu : Mat))

    (hP :
      Pl = d7Reflection signed Pu)

    (hδ :
      ‖Pu*(↑Nu⁻¹ : Mat)-1‖ ≤ δ) :

    ‖Pl*(↑Nl⁻¹ : Mat)-1‖ ≤ δ := by

  rw [d7_lower_matching_norm
    signed Nu Nl Pu Pl hN hP]

  exact hδ

/-- The already proved upper exit-shift
estimate transfers to the physical lower
endpoint without any new Airy estimates. -/
theorem d7_lower_shifted_circle_bound
    (Nu Nl : Matˣ)
    (Pu Pl : Mat)
    (f φ : ℂ)
    (q κ ε ρ K M δ : ℝ)

    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hK : 0 ≤ K)

    (hδ :
      ‖Pu*(↑Nu⁻¹ : Mat)-1‖ ≤ δ)

    (hNu :
      ‖(Nu : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hNui :
      ‖(↑Nu⁻¹ : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hM : ‖f‖ ≤ M)

    (hphase :
      φ.re ≤ -(κ*ε*ρ^(3/2 : ℝ)))

    (hNl :
      (Nl : Mat) =
        d7Reflection false (Nu : Mat))

    (hPl :
      Pl =
        d7Reflection false
          (d7ShiftExit true Pu
            (d7ExitCoefficient f φ q))) :

    ‖Pl*(↑Nl⁻¹ : Mat)-1‖ ≤

      δ+(1+δ)*
        (K^2*M/Real.sqrt ρ)*
          Real.exp
            (-(q*κ*ε*ρ^(3/2 : ℝ))) := by

  rw [d7_lower_matching_norm false
    Nu Nl
    (d7ShiftExit true Pu
      (d7ExitCoefficient f φ q))
    Pl hNl hPl]

  exact d7_exit_shift_circle_bound
    Nu Pu f φ
    q κ ε ρ K M δ
    hq hρ hK
    hδ hNu hNui hM hphase

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7Reflection_mul
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Reflection_det
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Reflection_norm
#print axioms Nuttall.DeficitI.Airy.Saddle.d7WeightedRayJump_inverse_pair
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_lower_jump_same_labels
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_lower_jump_swapped_labels
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exp_reflection_integer_period
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_lower_matching_norm
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_lower_shifted_circle_bound

