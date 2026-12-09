import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt

namespace Nuttall.CenteredPure.Primitives

open scoped BigOperators

/-- Executable copies of the three integer kernels, separate from imports
of the analytic theorem. The bridge checks each pairing by definitional
equality, without using results from the candidate arithmetic runs. -/
def centeredIntegerRemainder (A : ℕ → ℤ) (m R : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (A (j+1)).natAbs * R^(j+1)

def wideReciprocalSqrtFloor (D n : ℕ) : ℕ := Nat.sqrt (D^2/n)

def scaledShiftCoeffInt (S M i j q : ℕ) : ℤ :=
  (M.choose i:ℤ)*∑ l ∈ Finset.HasAntidiagonal.antidiagonal j,
    let e := i-l.1+l.2
    let m := M-i-l.2
    if e ≤ q then
      (i.choose l.1:ℤ)*((M-i).choose l.2:ℤ)*(-1:ℤ)^l.1 *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (q-e),
          (l.1.choose p.1:ℤ)*(m.choose p.2:ℤ)*(-1:ℤ)^p.2*
            (S:ℤ)^(l.1-p.1)*(S:ℤ)^(m-p.2)
    else 0

end Nuttall.CenteredPure.Primitives
