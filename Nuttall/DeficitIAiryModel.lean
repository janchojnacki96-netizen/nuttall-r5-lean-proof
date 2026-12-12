module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! The four sector matrices in §8 of `Dowod_deficytu.tex`. The algebra works
for arbitrary columns satisfying the Airy connection formula. The adapter
below constructs those columns from a scalar solution and its derivative. -/

@[expose] public section

namespace Nuttall.DeficitI.Airy

noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Col := Fin 2 → ℂ

/-- Open sectors in order of the four rows of the manuscript's table. -/
inductive Sector
  | upperRight | upperLeft | lowerLeft | lowerRight
  deriving DecidableEq

/-- Matrix with the given two columns in order. -/
def columns (a b : Col) : Mat := Matrix.of fun i => ![a i, b i]

def sectorMatrix (c₀ c₁ c₂ : Col) : Sector → Mat
  | .upperRight => columns c₀ (-c₂)
  | .upperLeft => columns (-c₁) (-c₂)
  | .lowerLeft => columns (-c₂) c₁
  | .lowerRight => columns c₀ c₁

/-- The branch of the cube root of unity used for the rotations in §8. -/
def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

def rotated (Ai : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  omega ^ j * Ai (omega ^ j * z)

def airyColumn (Ai : ℂ → ℂ) (j : ℕ) (z : ℂ) : Col :=
  ![(Real.sqrt (2 * Real.pi) : ℂ) * rotated Ai j z,
    (Real.sqrt (2 * Real.pi) : ℂ) * (-Complex.I * deriv (rotated Ai j) z)]

/-- Differentiating the scalar connection formula also supplies the second
row of the jump table. This interface only needs first derivatives. -/
theorem airyColumn_connection (Ai : ℂ → ℂ) (hAi : Differentiable ℂ Ai)
    (hconn : ∀ z, rotated Ai 0 z + rotated Ai 1 z + rotated Ai 2 z = 0)
    (z : ℂ) : airyColumn Ai 0 z + airyColumn Ai 1 z + airyColumn Ai 2 z = 0 := by
  have hd (j : ℕ) : DifferentiableAt ℂ (rotated Ai j) z :=
    ((hAi _).comp z (differentiableAt_id.const_mul _)).const_mul _
  have hfun : (fun w => rotated Ai 0 w + rotated Ai 1 w + rotated Ai 2 w) =
      fun _ => 0 := funext hconn
  have hder := congrArg (fun f : ℂ → ℂ => deriv f z) hfun
  have hsum := (((hd 0).hasDerivAt.add (hd 1).hasDerivAt).add (hd 2).hasDerivAt).deriv
  change deriv (fun w => rotated Ai 0 w + rotated Ai 1 w + rotated Ai 2 w) z = _ at hsum
  rw [hsum, deriv_const] at hder
  funext i
  let k : ℂ := Real.sqrt (2 * Real.pi)
  fin_cases i
  · change k * rotated Ai 0 z + k * rotated Ai 1 z + k * rotated Ai 2 z = 0
    rw [← mul_add, ← mul_add, hconn z, mul_zero]
  · change k * (-Complex.I * deriv (rotated Ai 0) z) +
        k * (-Complex.I * deriv (rotated Ai 1) z) + k * (-Complex.I * deriv (rotated Ai 2) z) = 0
    linear_combination -(k * Complex.I) * hder

end

end Nuttall.DeficitI.Airy
