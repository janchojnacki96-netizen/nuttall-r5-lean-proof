import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open scoped BigOperators

/-- Integer data from a proposed pointwise witness. The scale of the
approximate Hankel entries is kept separate from the integer basis. -/
structure PointWitnessArithmeticData where
  dimension : ℕ
  scale : ℕ
  coefficients : Array ℤ
  triangular : Array (Array ℤ)
  rowBound : ℕ
  residualBound : ℕ
  errorBound : ℕ

namespace PointWitnessArithmeticData

def c (d : PointWitnessArithmeticData) : Matrix (Fin d.dimension) (Fin d.dimension) ℤ :=
  Matrix.of fun i j => if j ≤ i then ((d.triangular[i.val]?.getD #[])[j.val]?).getD 0 else 0

def b (d : PointWitnessArithmeticData) : Matrix (Fin d.dimension) (Fin d.dimension) ℤ :=
  Matrix.of fun i j => d.coefficients[i.val+j.val]?.getD 0

def f (d : PointWitnessArithmeticData) := d.c*d.b

def pivot (d : PointWitnessArithmeticData) (i : Fin d.dimension) : ℤ := d.f i i*d.c i i

def check (d : PointWitnessArithmeticData) (firstIncorrect : ℕ) : Bool :=
  decide (0 < d.scale) &&
  ((List.finRange d.dimension).all fun i =>
    decide ((∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ)) &&
    ((List.finRange d.dimension).all fun j =>
      if j < i then decide (|d.f i j| ≤ (d.residualBound:ℤ)) else true) &&
    decide ((d.dimension:ℤ)*
      ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) < |d.pivot i|) &&
    decide ((0 < d.pivot i) ↔ ((i.val%2=0) ↔ (i.val+1≠firstIncorrect))))

/-- The arithmetic checker contains no assertion about the true moments. -/
theorem bounds_of_check (d : PointWitnessArithmeticData) {q : ℕ} (h : d.check q = true) :
    0 < d.scale ∧
    ∀ i : Fin d.dimension,
      (∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ) ∧
      (∀ j : Fin d.dimension, j < i → |d.f i j| ≤ (d.residualBound:ℤ)) ∧
      (d.dimension:ℤ)*
        ((d.rowBound:ℤ)*d.residualBound+d.errorBound*(d.rowBound:ℤ)^2) < |d.pivot i| ∧
      ((0 < d.pivot i) ↔ ((i.val%2=0) ↔ (i.val+1≠q))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i => ?_⟩
  have H := List.all_eq_true.mp h.2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨hr,hf⟩,hm⟩,hs⟩ := H
  refine ⟨hr,fun j hj => ?_,hm,hs⟩
  have HJ := List.all_eq_true.mp hf j (List.mem_finRange j)
  simpa only [if_pos hj,decide_eq_true_eq] using HJ

#print axioms bounds_of_check

end PointWitnessArithmeticData
end Nuttall
