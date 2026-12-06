import Nuttall.ShiftedToeplitzBlock
import Nuttall.UpperToeplitzConvolution

namespace Nuttall

/-- Identify the shifted coefficient minor with the rectangular
selection inside any sufficiently large upper Toeplitz section. -/
theorem shiftedToeplitzBlock_eq_upperSection (a : ℕ → ℝ)
    {r m n : ℕ} (hm : r+n ≤ m) :
    let row (i : Fin r) : Fin m := ⟨i.val,by have := i.isLt; omega⟩
    let col (i : Fin r) : Fin m := ⟨i.val+n,by have := i.isLt; omega⟩
    shiftedToeplitzBlock a n r = (upperToeplitz m a).submatrix row col := by
  intro row col
  ext i j
  change (if i.val ≤ n+j.val then a (n+j.val-i.val) else 0) =
    (if i.val ≤ j.val+n then a (j.val+n-i.val) else 0)
  rw [Nat.add_comm n j.val]

#print axioms shiftedToeplitzBlock_eq_upperSection

end Nuttall
