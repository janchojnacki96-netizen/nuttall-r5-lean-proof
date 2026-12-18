import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitI.JumpAlgebra

open scoped Matrix

noncomputable section

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Row2 := Fin 2 → ℂ

def upper (z : ℂ) : Mat2 :=
  !![1, z; 0, 1]

def lower (z : ℂ) : Mat2 :=
  !![1, 0; z, 1]

def core (f : ℂ) : Mat2 :=
  !![0, f; -f⁻¹, 0]

def coreInv (f : ℂ) : Mat2 :=
  !![0, -f; f⁻¹, 0]

def gauge (t : ℂ) : Mat2 :=
  !![t⁻¹, 0; 0, t]

def gaugeInv (t : ℂ) : Mat2 :=
  !![t, 0; 0, t⁻¹]

def triangular (a f b : ℂ) : Mat2 :=
  !![a, f; 0, b]

theorem lower_zero : lower 0 = 1 := by
  simp [lower, Matrix.one_fin_two]

theorem lower_mul (x y : ℂ) :
    lower x * lower y = lower (x + y) := by
  simp [lower, Matrix.mul_fin_two]

theorem upper_inverse (z : ℂ) :
    upper z * upper (-z) = 1 ∧
    upper (-z) * upper z = 1 := by
  constructor <;>
    simp [upper, Matrix.mul_fin_two,
      Matrix.one_fin_two]

theorem lower_inverse (z : ℂ) :
    lower z * lower (-z) = 1 ∧
    lower (-z) * lower z = 1 := by
  constructor <;> simp [lower_mul, lower_zero]

theorem core_inverse (f : ℂ) (hf : f ≠ 0) :
    core f * coreInv f = 1 ∧
    coreInv f * core f = 1 := by
  constructor <;>
    simp [core, coreInv, Matrix.mul_fin_two,
      Matrix.one_fin_two, hf]

theorem gauge_inverse (t : ℂ) (ht : t ≠ 0) :
    gauge t * gaugeInv t = 1 ∧
    gaugeInv t * gauge t = 1 := by
  constructor <;>
    simp [gauge, gaugeInv, Matrix.mul_fin_two,
      Matrix.one_fin_two, ht]

/-- Pure algebra: no contour or boundary values. -/
theorem normalize_jump (tm tp F : ℂ) :
    gaugeInv tm * upper F * gauge tp =
      triangular (tm * tp⁻¹)
        (F * tm * tp) (tm⁻¹ * tp) := by
  simp [gaugeInv, upper, gauge, triangular,
    Matrix.mul_fin_two, mul_assoc,
    mul_comm, mul_left_comm]

theorem normalize_ray (t F : ℂ) (ht : t ≠ 0) :
    gaugeInv t * upper F * gauge t =
      upper (F * t * t) := by
  rw [normalize_jump, mul_inv_cancel₀ ht,
    inv_mul_cancel₀ ht]
  rfl

theorem factor_expand (f r s : ℂ) :
    lower r * core f * lower s =
      !![f * s, f; r * f * s - f⁻¹, r * f] := by
  simp [lower, core, Matrix.mul_fin_two,
    sub_eq_add_neg, add_comm]

/-- Exact weighted factorization on the main arc. -/
theorem weighted_factor (f a b : ℂ)
    (hf : f ≠ 0) (hab : a * b = 1) :
    lower (f⁻¹ * b) * core f *
        lower (f⁻¹ * a) =
      triangular a f b := by
  have hr : f * (f⁻¹ * a) = a := by
    rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]

  have hl : (f⁻¹ * b) * f = b := by
    calc
      _ = (f⁻¹ * f) * b := by ring
      _ = b := by rw [inv_mul_cancel₀ hf, one_mul]

  have hz :
      (f⁻¹ * b) * f * (f⁻¹ * a) - f⁻¹ = 0 := by
    rw [hl]
    calc
      _ = f⁻¹ * (a * b) - f⁻¹ := by ring
      _ = 0 := by rw [hab, mul_one, sub_self]

  unfold triangular
  rw [factor_expand, hr, hz, hl]

/-- Transport an abstract row jump by right gauges.
The supplied equality is purely algebraic. -/
theorem row_transport_jump
    {ym yp : Row2} {J A Ai B : Mat2}
    (hY : yp = ym ᵥ* J)
    (hA : A * Ai = 1) :
    yp ᵥ* B =
      (ym ᵥ* A) ᵥ* (Ai * J * B) := by
  simp only [hY, Matrix.vecMul_vecMul,
    ← mul_assoc, hA, one_mul]

theorem row_recover
    (y : Row2) {A B : Mat2}
    (hAB : A * B = 1) :
    (y ᵥ* A) ᵥ* B = y := by
  rw [Matrix.vecMul_vecMul, hAB,
    Matrix.vecMul_one]

theorem row_mul_eq_zero_iff
    (y : Row2) {A B : Mat2}
    (hAB : A * B = 1) :
    y ᵥ* A = 0 ↔ y = 0 := by
  constructor
  · intro hz
    have H := row_recover y hAB
    rw [hz, Matrix.zero_vecMul] at H
    exact H.symm
  · intro hz
    rw [hz, Matrix.zero_vecMul]

/-- On K, opening the lens leaves precisely J_f. -/
theorem lens_core_row
    {um up : Row2} {f a b : ℂ}
    (hf : f ≠ 0) (hab : a * b = 1)
    (hU : up = um ᵥ* triangular a f b) :
    up ᵥ* lower (-(f⁻¹ * a)) =
      (um ᵥ* lower (f⁻¹ * b)) ᵥ* core f := by
  rw [hU, ← weighted_factor f a b hf hab]
  simp only [Matrix.vecMul_vecMul, mul_assoc,
    lower_mul, add_neg_cancel, lower_zero,
    mul_one]

/-- Left lens boundary, oriented upwards:
plus is outside, minus is inside. -/
theorem lens_left_edge (u : Row2) (r : ℂ) :
    u = (u ᵥ* lower (-r)) ᵥ* lower r := by
  exact (row_recover u (lower_inverse r).2).symm


end

end Nuttall.DeficitI.JumpAlgebra
