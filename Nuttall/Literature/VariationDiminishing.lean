import Mathlib.Data.List.OfFn
import Mathlib.Data.List.SignVariations
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic

namespace Nuttall.Literature
open scoped Matrix

/-- Total nonnegativity of a real rectangular matrix in the natural index order. -/
def RectangularTotallyNonnegative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ min m n → ∀ (rows : Fin q → Fin m) (cols : Fin q → Fin n),
    StrictMono rows → StrictMono cols → 0 ≤ (A.submatrix rows cols).det

/-- The forward implication of Theorem 1.1(1) ⇒ the first sentence of (2),
Choudhury, Kannan and Khare, Bull. Lond. Math. Soc. 53 (2021), 981–990,
doi:10.1112/blms.12475. Sign changes are counted after deleting zeros.
https://arxiv.org/abs/2007.09999 -/
axiom variationDiminishing {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : RectangularTotallyNonnegative A)
    (v : Fin n → ℝ) :
    (List.ofFn (A *ᵥ v)).signVariations ≤ (List.ofFn v).signVariations

end Nuttall.Literature
