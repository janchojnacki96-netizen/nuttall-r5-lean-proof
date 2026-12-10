import Nuttall.DeficitIAiryMatchingAdapter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI.Airy.Saddle

noncomputable section

/-- Explicit angles of the two algebraic traces.
Only the negative ray has different angles. -/
def d7TraceAngle (ray : Ray) (plus : Bool) : ℝ :=
  match ray with
  | .positive => 0
  | .upperOblique => 2 * Real.pi / 3
  | .lowerOblique => -(2 * Real.pi / 3)
  | .negative =>
      if plus then Real.pi else -Real.pi

def d7B0Jump (ray : Ray) : Mat :=
  if ray = Ray.negative then ray.jump else 1

/-- The leading Airy factor has precisely J₁
as its negative-ray right jump. -/
theorem d7B0_negative_jump (z : ℂ) :
    d7B0 z Real.pi =
      d7B0 z (-Real.pi) * Ray.negative.jump := by

  have H := d7PolarPower_boundary_values ‖z‖
  have hp := H.1
  have hm := H.2.1
  simp only [one_div] at hp hm

  apply Matrix.ext
  intro i j

  fin_cases i <;> fin_cases j <;>
    simp [
      d7B0, d7Left, d7Constant,
      Ray.jump, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two,
      hp, hm
    ] <;>
    ring_nf <;> (try simp only [Complex.I_sq]) <;> ring

/-- All four leading-factor trace relations. -/
theorem d7B0_ray_jump (z : ℂ) (ray : Ray) :
    d7B0 z (d7TraceAngle ray true) =
      d7B0 z (d7TraceAngle ray false) *
        d7B0Jump ray := by

  cases ray <;>
    simp [d7TraceAngle, d7B0Jump,
      d7B0_negative_jump]

/-- Opposite boundary phases exchange the
two diagonal exponential entries. -/
theorem d7ColumnExp_negative_swap (z : ℂ) :

    (d7ColumnExp z Real.pi false =
      d7ColumnExp z (-Real.pi) true) ∧

    (d7ColumnExp z Real.pi true =
      d7ColumnExp z (-Real.pi) false) := by

  have H := (d7PolarPower_boundary_values ‖z‖).2.2

  constructor <;>
    simp only [d7ColumnExp, Bool.false_eq_true,
      if_false, if_true, H] <;>
    congr 1 <;> ring

theorem d7Right_negative_swap (z : ℂ) :

    (d7Right z Real.pi =
      d7RightInverse z (-Real.pi)) ∧

    (d7RightInverse z Real.pi =
      d7Right z (-Real.pi)) := by

  obtain ⟨h0, h1⟩ :=
    d7ColumnExp_negative_swap z

  constructor

  · simp only [d7Right, d7RightInverse, h0, h1]

  · simp only [d7RightInverse, d7Right, h0, h1]

theorem d7Right_ray_trace (z : ℂ) (ray : Ray) :
    d7Right z (d7TraceAngle ray true) =
      if ray = Ray.negative then
        d7RightInverse z (d7TraceAngle ray false)
      else
        d7Right z (d7TraceAngle ray false) := by

  cases ray <;>
    simp [d7TraceAngle,
      (d7Right_negative_swap z).1]

/-! Weight factors and the weighted core jump.
The half-weight values are explicit inputs,
not assumed analytic functions. -/

def d7Weight (t : ℂ) : Mat :=
  !![t, 0; 0, t⁻¹]

def d7WeightInverse (t : ℂ) : Mat :=
  !![t⁻¹, 0; 0, t]

def d7WeightedCore (f : ℂ) : Mat :=
  !![0, f; -f⁻¹, 0]

theorem d7Weight_inverse_pair
    (t : ℂ) (ht : t ≠ 0) :
    d7Weight t * d7WeightInverse t = 1 ∧
      d7WeightInverse t * d7Weight t = 1 := by

  constructor <;>
    simp [d7Weight, d7WeightInverse,
      Matrix.mul_fin_two, Matrix.one_fin_two, ht]

/-- Exact compatibility of the weighted core
with the two half-weight traces.

The product condition is essential. -/
theorem d7_weight_core_compat
    (tm tp f : ℂ)
    (hm : tm ≠ 0)
    (hp : tp ≠ 0)
    (hf : tm*tp = f) :

    d7WeightedCore f * d7Weight tp =
      d7Weight tm * Ray.negative.jump := by

  have htop : (tm*tp)*tp⁻¹ = tm := by
    rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]

  have hbottom : (tm*tp)⁻¹*tp = tm⁻¹ := by
    field_simp [hm, hp] <;> ring

  rw [← hf]

  simp [d7WeightedCore, d7Weight,
    Ray.jump, Matrix.mul_fin_two,
    htop, hbottom]
  calc
    tp⁻¹ * tm⁻¹ * tp = (tm * tp)⁻¹ * tp := by rw [mul_inv_rev]
    _ = tm⁻¹ := hbottom

theorem d7_weight_core_transport
    (tm tp f : ℂ)
    (hm : tm ≠ 0)
    (hp : tp ≠ 0)
    (hf : tm*tp = f) :

    d7Weight tm * Ray.negative.jump *
      d7WeightInverse tp =
        d7WeightedCore f := by

  rw [← d7_weight_core_compat tm tp f hm hp hf,
    mul_assoc,
    (d7Weight_inverse_pair tp hp).1,
    mul_one]

/-! Abstract cancellation of common right jumps. -/

/-- No regularity or invertibility of Xm or Xp
is needed. Only Bm and Bp are units. -/
theorem d7_common_right_jump_cancel
    (Xm Xp : Mat)
    (Bm Bp : Matˣ)
    (J : Mat)
    (hX : Xp = Xm*J)
    (hB : (Bp : Mat) = (Bm : Mat)*J) :

    Xp * (↑Bp⁻¹ : Mat) =
      Xm * (↑Bm⁻¹ : Mat) := by

  have hJ :
      J = (↑Bm⁻¹ : Mat)*(Bp : Mat) := by

    rw [hB, ← mul_assoc,
      Units.inv_mul, one_mul]

  calc
    _ = (Xm*(↑Bm⁻¹ : Mat)) *
          ((Bp : Mat)*(↑Bp⁻¹ : Mat)) := by

      rw [hX, hJ]
      simp only [mul_assoc]

    _ = _ := by rw [Units.mul_inv, mul_one]

def d7Prefactor
    (N F : Mat) (z : ℂ) (θ : ℝ) : Mat :=
  N * F * d7B0Inverse z θ

/-- General algebraic gluing of the prefactor
at a common point of any of the four rays. -/
theorem d7_prefactor_no_jump_of_compat
    (Nm Np Fm Fp : Mat)
    (z : ℂ) (hz : z ≠ 0)
    (ray : Ray)

    (hNF :
      Np*Fp = Nm*Fm*d7B0Jump ray) :

    d7Prefactor Np Fp z (d7TraceAngle ray true) =
      d7Prefactor Nm Fm z
        (d7TraceAngle ray false) := by

  have hB :
      (d7B0Unit z (d7TraceAngle ray true) hz :
        Mat) =
      (d7B0Unit z (d7TraceAngle ray false) hz :
        Mat) * d7B0Jump ray := by

    simpa only [d7B0Unit_val] using
      d7B0_ray_jump z ray

  unfold d7Prefactor

  simpa only [d7B0Unit_inv] using
    d7_common_right_jump_cancel
      (Nm*Fm) (Np*Fp)
      (d7B0Unit z (d7TraceAngle ray false) hz)
      (d7B0Unit z (d7TraceAngle ray true) hz)
      (d7B0Jump ray)
      hNF hB

/-- Physical negative-ray prefactor cancellation.

The outer-model jump is an explicit hypothesis,
as is compatibility of the two half-weights. -/
theorem d7_prefactor_negative_no_jump
    (Nm Np : Mat)
    (z : ℂ) (hz : z ≠ 0)
    (tm tp f : ℂ)
    (hm : tm ≠ 0)
    (hp : tp ≠ 0)
    (hf : tm*tp = f)
    (hN : Np = Nm*d7WeightedCore f) :

    d7Prefactor Np (d7Weight tp) z Real.pi =
      d7Prefactor Nm (d7Weight tm) z
        (-Real.pi) := by

  have hNF :
      Np*d7Weight tp =
        Nm*d7Weight tm*d7B0Jump Ray.negative := by

    have hJ : d7B0Jump Ray.negative =
        Ray.negative.jump := by
      simp [d7B0Jump]

    rw [hN, hJ, mul_assoc,
      d7_weight_core_compat tm tp f hm hp hf,
      ← mul_assoc]

  exact d7_prefactor_no_jump_of_compat
    Nm Np
    (d7Weight tm) (d7Weight tp)
    z hz Ray.negative hNF

/-- Away from the cut, equality of both input
traces is sufficient for prefactor cancellation. -/
theorem d7_prefactor_off_cut_no_jump
    (Nm Np Fm Fp : Mat)
    (z : ℂ) (hz : z ≠ 0)
    (ray : Ray)
    (hray : ray ≠ Ray.negative)
    (hN : Np = Nm)
    (hF : Fp = Fm) :

    d7Prefactor Np Fp z (d7TraceAngle ray true) =
      d7Prefactor Nm Fm z
        (d7TraceAngle ray false) := by

  apply d7_prefactor_no_jump_of_compat
    Nm Np Fm Fp z hz ray

  rw [hN, hF]
  simp [d7B0Jump, hray]

/-! Exact right-tail factors of the local model. -/

def d7Tail (z : ℂ) (θ : ℝ) (t : ℂ) : Mat :=
  d7RightInverse z θ * d7WeightInverse t

def d7TailInverse
    (z : ℂ) (θ : ℝ) (t : ℂ) : Mat :=
  d7Weight t * d7Right z θ

private theorem d7Right_entries (z : ℂ) (θ : ℝ) :
    d7Right z θ =
      !![d7ColumnExp z θ false, 0;
         0, d7ColumnExp z θ true] := by

  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [d7Right, Matrix.diagonal_apply]

private theorem d7RightInverse_entries
    (z : ℂ) (θ : ℝ) :
    d7RightInverse z θ =
      !![d7ColumnExp z θ true, 0;
         0, d7ColumnExp z θ false] := by

  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [d7RightInverse, Matrix.diagonal_apply]

theorem d7Tail_inverse_pair
    (z : ℂ) (θ : ℝ)
    (t : ℂ) (ht : t ≠ 0) :

    d7Tail z θ t * d7TailInverse z θ t = 1 ∧
      d7TailInverse z θ t * d7Tail z θ t = 1 := by

  have hT :
      d7Right z θ * d7RightInverse z θ = 1 :=
    (d7RightUnit z θ).mul_inv

  have hTi :
      d7RightInverse z θ * d7Right z θ = 1 :=
    (d7RightUnit z θ).inv_mul

  obtain ⟨hF, hFi⟩ :=
    d7Weight_inverse_pair t ht

  unfold d7Tail d7TailInverse

  constructor

  · calc
      _ = d7RightInverse z θ *
            (d7WeightInverse t*d7Weight t) *
              d7Right z θ := by
        simp only [mul_assoc]

      _ = _ := by rw [hFi, mul_one, hTi]

  · calc
      _ = d7Weight t *
            (d7Right z θ*d7RightInverse z θ) *
              d7WeightInverse t := by
        simp only [mul_assoc]

      _ = _ := by rw [hT, mul_one, hF]

/-- On the cut the opposite phases cancel
against the antidiagonal jump. -/
theorem d7Right_negative_sandwich (z : ℂ) :

    d7Right z (-Real.pi) *
      Ray.negative.jump *
        d7Right z (-Real.pi) =
      Ray.negative.jump := by

  have hab :=
    d7ColumnExp_mul_opposite z (-Real.pi)

  have hba :
      d7ColumnExp z (-Real.pi) true *
        d7ColumnExp z (-Real.pi) false = 1 := by
    rw [mul_comm, hab]

  simp [d7Right_entries, Ray.jump,
    Matrix.mul_fin_two, hab, hba]

/-- Exact weighted core jump of the right tail. -/
theorem d7_tail_negative_jump
    (z : ℂ)
    (tm tp f : ℂ)
    (hm : tm ≠ 0)
    (hp : tp ≠ 0)
    (hf : tm*tp = f) :

    d7TailInverse z (-Real.pi) tm *
      Ray.negative.jump *
        d7Tail z Real.pi tp =
      d7WeightedCore f := by

  unfold d7Tail d7TailInverse

  rw [(d7Right_negative_swap z).2]

  calc
    _ = d7Weight tm *
          (d7Right z (-Real.pi) *
            Ray.negative.jump *
              d7Right z (-Real.pi)) *
          d7WeightInverse tp := by
      simp only [mul_assoc]

    _ = _ := by
      rw [d7Right_negative_sandwich,
        d7_weight_core_transport tm tp f hm hp hf]

/-- Off-cut triangular jumps with the exact
same trace of the exponential and half-weight.

Both oblique rays have the lower jump. -/
theorem d7_tail_same_trace_jumps
    (z : ℂ) (θ : ℝ)
    (t : ℂ) (ht : t ≠ 0) :

    (d7TailInverse z θ t *
      Ray.positive.jump *
        d7Tail z θ t =
      !![1, (t*d7ColumnExp z θ false)^2;
         0, 1]) ∧

    (d7TailInverse z θ t *
      Ray.upperOblique.jump *
        d7Tail z θ t =
      !![1, 0;
         ((t*d7ColumnExp z θ false)^2)⁻¹, 1]) := by

  let a := d7ColumnExp z θ false
  let b := d7ColumnExp z θ true

  let x := t*a
  let y := t⁻¹*b

  have hab : a*b = 1 :=
    d7ColumnExp_mul_opposite z θ

  have hxy : x*y = 1 := by

    calc
      _ = (t*t⁻¹)*(a*b) := by
        unfold x y
        ring

      _ = _ := by
        rw [mul_inv_cancel₀ ht, hab, mul_one]

  have hyx : y*x = 1 := by
    rw [mul_comm, hxy]

  have hx : x ≠ 0 := by
    intro h
    simp [h] at hxy

  have hy : y = x⁻¹ := by

    calc
      y = y*(x*x⁻¹) := by
        rw [mul_inv_cancel₀ hx, mul_one]

      _ = _ := by
        rw [← mul_assoc, hyx, one_mul]

  have hD :
      d7Tail z θ t = !![y, 0; 0, x] := by

    unfold d7Tail
    rw [d7RightInverse_entries]

    simp [d7WeightInverse, Matrix.mul_fin_two,
      x, y, a, b, mul_comm]

  have hDi :
      d7TailInverse z θ t = !![x, 0; 0, y] := by

    unfold d7TailInverse
    rw [d7Right_entries]

    simp [d7Weight, Matrix.mul_fin_two,
      x, y, a, b]

  rw [hD, hDi]

  change
    (!![x, 0; 0, y] * Ray.positive.jump *
      !![y, 0; 0, x] =
      !![1, x^2; 0, 1]) ∧

    (!![x, 0; 0, y] * Ray.upperOblique.jump *
      !![y, 0; 0, x] =
      !![1, 0; (x^2)⁻¹, 1])

  constructor

  · simp [Ray.jump, Matrix.mul_fin_two,
      hxy, hyx, pow_two]

  · have hy2 : y*y = (x^2)⁻¹ := by
      rw [hy, ← inv_pow, pow_two]

    simp [Ray.jump, Matrix.mul_fin_two,
      hxy, hyx, hy2]

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7B0_ray_jump
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Right_ray_trace
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_weight_core_compat
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_prefactor_no_jump_of_compat
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_prefactor_negative_no_jump
#print axioms Nuttall.DeficitI.Airy.Saddle.d7Tail_inverse_pair
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_tail_negative_jump
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_tail_same_trace_jumps

