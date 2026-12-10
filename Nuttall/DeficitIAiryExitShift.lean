import Nuttall.DeficitIAiryPrefactorJumps
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

open scoped Matrix.Norms.Operator

noncomputable section

/-- Upper triangular correction for moving
the outgoing auxiliary ray downwards. -/
def d7ExitShear (v : ℂ) : Mat :=
  !![1, v; 0, 1]

def d7ExitCoefficient
    (f φ : ℂ) (q : ℝ) : ℂ :=
  f * Complex.exp ((q : ℂ)*φ)

theorem d7ExitShear_inverse (v : ℂ) :
    d7ExitShear v * d7ExitShear (-v) = 1 ∧
    d7ExitShear (-v) * d7ExitShear v = 1 := by

  constructor <;>
    simp [d7ExitShear,
      Matrix.mul_fin_two,
      Matrix.one_fin_two]

theorem d7ExitShear_det (v : ℂ) :
    (d7ExitShear v).det = 1 := by

  simp [d7ExitShear, Matrix.det_fin_two]

/-- Identify the actual upper jump from the
previously verified tail conjugation.

Both the half-weight and the local phase
identity are explicit physical hypotheses. -/
theorem d7_exit_tail_jump
    (z : ℂ) (θ : ℝ)
    (t f φ : ℂ) (q : ℝ)
    (ht : t ≠ 0)
    (hf : t^2 = f)
    (hphase :
      -(4/3 : ℂ)*d7PolarPower ‖z‖ θ (3/2) =
        (q : ℂ)*φ) :

    d7TailInverse z θ t *
      Ray.positive.jump *
        d7Tail z θ t =
      d7ExitShear (d7ExitCoefficient f φ q) := by

  have ha :
      (d7ColumnExp z θ false)^2 =
        Complex.exp ((q : ℂ)*φ) := by

    change
      (Complex.exp
        (-(2/3 : ℂ)*
          (1*d7PolarPower ‖z‖ θ (3/2))))^2 = _

    rw [one_mul, pow_two, ← Complex.exp_add]

    congr 1

    calc
      _ = -(4/3 : ℂ) *
            d7PolarPower ‖z‖ θ (3/2) := by ring

      _ = _ := hphase

  rw [(d7_tail_same_trace_jumps z θ t ht).1]

  unfold d7ExitShear d7ExitCoefficient

  rw [mul_pow, hf, ha]

/-- The actual Airy model has the required
auxiliary outgoing jump, provided the common
prefactor trace and the physical phase identity
have been supplied.

No analyticity of E is assumed here. -/
theorem d7_auxiliary_exit_jump
    (E : Mat) (z : ℂ)
    (t f φ : ℂ) (q : ℝ)
    (ht : t ≠ 0)
    (hf : t^2 = f)
    (hphase :
      -(4/3 : ℂ)*d7PolarPower ‖z‖ 0 (3/2) =
        (q : ℂ)*φ) :

    E * physicalAiryMatrix z Ray.positive.plusSide *
        d7Tail z 0 t =

    (E * physicalAiryMatrix z Ray.positive.minusSide *
        d7Tail z 0 t) *
      d7ExitShear (d7ExitCoefficient f φ q) := by

  let A := physicalAiryMatrix
    z Ray.positive.minusSide

  let D := d7Tail z 0 t
  let Di := d7TailInverse z 0 t
  let J := Ray.positive.jump

  have hD : D*Di = 1 :=
    (d7Tail_inverse_pair z 0 t ht).1

  have hJ :
      Di*J*D =
        d7ExitShear
          (d7ExitCoefficient f φ q) :=

    d7_exit_tail_jump
      z 0 t f φ q ht hf hphase

  rw [physicalAiryMatrix_jump z Ray.positive]

  change
    E*(A*J)*D =
      (E*A*D) *
        d7ExitShear
          (d7ExitCoefficient f φ q)

  calc
    _ = (E*A*D)*(Di*J*D) := by

      symm

      calc
        _ = E*A*(D*Di)*J*D := by
          simp only [mul_assoc]

        _ = _ := by
          rw [hD, mul_one] <;>
            simp only [mul_assoc]

    _ = _ := by rw [hJ]

/-- Modify only the points inside the wedge. -/
def d7ShiftExit
    (inside : Bool) (P : Mat) (v : ℂ) : Mat :=
  if inside then P*d7ExitShear v else P

/-- Old outgoing ray:
minus is inside the wedge, plus is outside.

The auxiliary jump disappears. -/
theorem d7_exit_shift_old_trace
    (Pm Pp : Mat) (v : ℂ)
    (hP : Pp = Pm*d7ExitShear v) :

    d7ShiftExit false Pp v =
      d7ShiftExit true Pm v := by

  simpa only [d7ShiftExit, Bool.false_eq_true,
    if_false, if_true] using hP

/-- New outgoing ray:
plus is inside the wedge, minus is outside.

The original model has matching traces here,
and the correction introduces the desired jump. -/
theorem d7_exit_shift_new_trace
    (Pm Pp : Mat) (v : ℂ)
    (hP : Pp = Pm) :

    d7ShiftExit true Pp v =
      d7ShiftExit false Pm v *
        d7ExitShear v := by

  simp [d7ShiftExit, hP]

theorem d7_exit_shift_det
    (inside : Bool) (P : Mat) (v : ℂ) :
    (d7ShiftExit inside P v).det = P.det := by

  cases inside <;>
    simp [d7ShiftExit, Matrix.det_mul,
      d7ExitShear_det]

/-- Exact row-sum operator norm of the
rank-one triangular correction. -/
theorem d7ExitShear_sub_one_norm (v : ℂ) :
    ‖d7ExitShear v - (1 : Mat)‖ = ‖v‖ := by

  let H : Mat := d7ExitShear v - 1

  have h0 :
      (∑ j : Fin 2, ‖H 0 j‖₊) = ‖v‖₊ := by

    simp [H, d7ExitShear,
      Matrix.sub_apply, Matrix.one_fin_two,
      Fin.sum_univ_two]

  have h1 :
      (∑ j : Fin 2, ‖H 1 j‖₊) = 0 := by

    simp [H, d7ExitShear,
      Matrix.sub_apply, Matrix.one_fin_two,
      Fin.sum_univ_two]

  have hsup :
      (Finset.univ.sup
        (fun i : Fin 2 =>
          ∑ j : Fin 2, ‖H i j‖₊)) = ‖v‖₊ := by

    apply le_antisymm

    · apply Finset.sup_le
      intro i hi

      fin_cases i

      · exact h0.le

      · change (∑ j : Fin 2, ‖H 1 j‖₊) ≤ ‖v‖₊
        rw [h1]
        exact bot_le

    · calc
        ‖v‖₊ =
          (∑ j : Fin 2, ‖H 0 j‖₊) :=
          h0.symm

        _ ≤ _ :=
          Finset.le_sup (f := fun i : Fin 2 => ∑ j : Fin 2, ‖H i j‖₊)
            (Finset.mem_univ (0 : Fin 2))

  change ‖H‖ = ‖v‖

  rw [Matrix.linfty_opNorm_def, hsup]
  rfl

/-- Exact perturbation identity.

The correction is conjugated by N,
not by the Airy exponential factors. -/
theorem d7_exit_shift_matching_identity
    (N : Matˣ) (P : Mat) (v : ℂ) :

    (P*d7ExitShear v)*(↑N⁻¹ : Mat)-1 =

      (P*(↑N⁻¹ : Mat)-1) +

      (P*(↑N⁻¹ : Mat)) *
        ((N : Mat)*(d7ExitShear v-1)*
          (↑N⁻¹ : Mat)) := by

  have H :
      (P*(↑N⁻¹ : Mat)) *
        ((N : Mat)*(d7ExitShear v-1)*
          (↑N⁻¹ : Mat)) =

      P*(d7ExitShear v-1)*
        (↑N⁻¹ : Mat) := by

    calc
      _ = P*((↑N⁻¹ : Mat)*(N : Mat)) *
            (d7ExitShear v-1)*
              (↑N⁻¹ : Mat) := by
        simp only [mul_assoc]

      _ = _ := by
        rw [Units.inv_mul, mul_one]

  rw [H]

  simp only [mul_sub, sub_mul, mul_one] <;>
    abel

/-- General operator perturbation estimate.

δ is the existing auxiliary matching error;
it is not recomputed in this module. -/
theorem d7_exit_shift_operator_bound
    (N : Matˣ) (P : Mat)
    (v : ℂ) (δ : ℝ)
    (hδ : ‖P*(↑N⁻¹ : Mat)-1‖ ≤ δ) :

    ‖(P*d7ExitShear v)*(↑N⁻¹ : Mat)-1‖ ≤

      δ+(1+δ)*
        (‖(N : Mat)‖*‖v‖*
          ‖(↑N⁻¹ : Mat)‖) := by

  have hP :
      ‖P*(↑N⁻¹ : Mat)‖ ≤ 1+δ := by

    calc
      _ = ‖(P*(↑N⁻¹ : Mat)-1)+1‖ := by
        rw [sub_add_cancel]

      _ ≤ ‖P*(↑N⁻¹ : Mat)-1‖ +
            ‖(1 : Mat)‖ :=
        norm_add_le _ _

      _ ≤ _ := by
        rw [norm_one]
        linarith only [hδ]

  have hH :
      ‖(N : Mat)*(d7ExitShear v-1)*
        (↑N⁻¹ : Mat)‖ ≤

      ‖(N : Mat)‖*‖v‖*
        ‖(↑N⁻¹ : Mat)‖ := by

    calc
      _ ≤
        (‖(N : Mat)‖*
          ‖d7ExitShear v-1‖)*
          ‖(↑N⁻¹ : Mat)‖ :=

        (Matrix.linfty_opNorm_mul
          ((N : Mat)*(d7ExitShear v-1))
          (↑N⁻¹ : Mat)).trans

          (mul_le_mul_of_nonneg_right
            (Matrix.linfty_opNorm_mul
              (N : Mat) (d7ExitShear v-1))
            (norm_nonneg _))

      _ = _ := by
        rw [d7ExitShear_sub_one_norm]

  have hcap :
      0 ≤ ‖(N : Mat)‖*‖v‖*
        ‖(↑N⁻¹ : Mat)‖ :=
    by positivity

  rw [d7_exit_shift_matching_identity]

  calc
    _ ≤
      ‖P*(↑N⁻¹ : Mat)-1‖ +

      ‖(P*(↑N⁻¹ : Mat)) *
        ((N : Mat)*(d7ExitShear v-1)*
          (↑N⁻¹ : Mat))‖ :=
        norm_add_le _ _

    _ ≤
      ‖P*(↑N⁻¹ : Mat)-1‖ +

      ‖P*(↑N⁻¹ : Mat)‖ *
        ‖(N : Mat)*(d7ExitShear v-1)*
          (↑N⁻¹ : Mat)‖ :=

      add_le_add le_rfl
        (Matrix.linfty_opNorm_mul _ _)

    _ ≤ _ :=

      add_le_add hδ
        (mul_le_mul hP hH
          (norm_nonneg _) (by linarith [norm_nonneg (P * (↑N⁻¹ : Mat) - 1)]))

/-- Exponential coefficient bound in the wedge.

The real-part estimate is an explicit input,
not a consequence of removable singularity. -/
theorem d7_exit_coefficient_bound
    (f φ : ℂ)
    (q κ ε ρ M : ℝ)
    (hq : 0 ≤ q)
    (hM : ‖f‖ ≤ M)
    (hphase :
      φ.re ≤ -(κ*ε*ρ^(3/2 : ℝ))) :

    ‖d7ExitCoefficient f φ q‖ ≤

      M*Real.exp
        (-(q*κ*ε*ρ^(3/2 : ℝ))) := by

  have hqφ :
      q*φ.re ≤ -(q*κ*ε*ρ^(3/2 : ℝ)) := by

    calc
      _ ≤ q*(-(κ*ε*ρ^(3/2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hphase hq

      _ = _ := by ring

  unfold d7ExitCoefficient

  rw [norm_mul, Complex.norm_exp,
    Complex.re_ofReal_mul]

  exact mul_le_mul hM
    (Real.exp_le_exp.mpr hqφ)
    (Real.exp_pos _).le
    ((norm_nonneg f).trans hM)

/-- Pointwise matching on the endpoint circle
after moving the auxiliary exit.

All geometric, phase, weight and outer-model
bounds are explicit hypotheses. -/
theorem d7_exit_shift_circle_bound
    (N : Matˣ) (P : Mat)
    (f φ : ℂ)
    (q κ ε ρ K M δ : ℝ)

    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hK : 0 ≤ K)

    (hδ :
      ‖P*(↑N⁻¹ : Mat)-1‖ ≤ δ)

    (hN :
      ‖(N : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hNi :
      ‖(↑N⁻¹ : Mat)‖ ≤ K/ρ^(1/4 : ℝ))

    (hM : ‖f‖ ≤ M)

    (hphase :
      φ.re ≤ -(κ*ε*ρ^(3/2 : ℝ))) :

    ‖d7ShiftExit true P
        (d7ExitCoefficient f φ q) *
          (↑N⁻¹ : Mat)-1‖ ≤

      δ+(1+δ)*
        (K^2*M/Real.sqrt ρ)*
          Real.exp
            (-(q*κ*ε*ρ^(3/2 : ℝ))) := by

  let v := d7ExitCoefficient f φ q

  have hv :
      ‖v‖ ≤ M*Real.exp
        (-(q*κ*ε*ρ^(3/2 : ℝ))) :=

    d7_exit_coefficient_bound
      f φ q κ ε ρ M hq.le hM hphase

  have hquarter :
      0 < ρ^(1/4 : ℝ) :=
    Real.rpow_pos_of_pos hρ _

  have hpow :
      ρ^(1/4 : ℝ)*ρ^(1/4 : ℝ) =
        Real.sqrt ρ := by

    rw [← Real.rpow_add hρ,
      Real.sqrt_eq_rpow]

    congr 1 <;> norm_num

  have hNN :
      ‖(N : Mat)‖*‖(↑N⁻¹ : Mat)‖ ≤
        K^2/Real.sqrt ρ := by

    calc
      _ ≤ (K/ρ^(1/4 : ℝ))*
            (K/ρ^(1/4 : ℝ)) :=

        mul_le_mul hN hNi
          (norm_nonneg _) (by positivity)

      _ = _ := by
        rw [← hpow]
        field_simp [hquarter.ne'] <;> ring

  have hδ0 : 0 ≤ δ :=
    (norm_nonneg _).trans hδ

  change
    ‖(P*d7ExitShear v)*
        (↑N⁻¹ : Mat)-1‖ ≤ _

  calc
    _ ≤ δ+(1+δ)*
          (‖(N : Mat)‖*‖v‖*
            ‖(↑N⁻¹ : Mat)‖) :=

      d7_exit_shift_operator_bound
        N P v δ hδ

    _ = δ+(1+δ)*
          ((‖(N : Mat)‖*
            ‖(↑N⁻¹ : Mat)‖)*‖v‖) := by ring

    _ ≤ δ+(1+δ)*
          ((K^2/Real.sqrt ρ)*
            (M*Real.exp
              (-(q*κ*ε*ρ^(3/2 : ℝ))))) := by

      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          (mul_le_mul hNN hv
            (norm_nonneg _) (by positivity))
          (show 0 ≤ (1 : ℝ) + δ by linarith))

    _ = _ := by ring

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exit_tail_jump
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_auxiliary_exit_jump
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exit_shift_old_trace
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exit_shift_new_trace
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exit_shift_det
#print axioms Nuttall.DeficitI.Airy.Saddle.d7ExitShear_sub_one_norm
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exit_shift_matching_identity
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_exit_shift_circle_bound

