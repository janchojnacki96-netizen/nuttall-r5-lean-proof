import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic

namespace Nuttall

/-- Shifted coefficient matrix. Negative subscripts in the paper
are represented by the lower-triangular zero cases. -/
noncomputable def shiftedToeplitzBlock (a : ℕ → ℝ) (n r : ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => if i.val ≤ n+j.val then a (n+j.val-i.val) else 0

end Nuttall
