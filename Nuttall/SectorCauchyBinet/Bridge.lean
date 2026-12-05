import Nuttall.Vendored.CauchyBinet
import Mathlib.Data.Real.Basic

namespace Nuttall

open scoped BigOperators
open Matrix Finset

/-- Selected minors of a matrix product are nonnegative if the two
families of factor minors are. One common positive intermediate
ordered set is sufficient for strict positivity. -/
theorem sector_selected_product_det_sign {n m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℝ)
    (row col : Fin n → Fin m)
    (hX : ∀ s : Finset (Fin m), ∀ hs : s.card=n,
      0 ≤ (X.submatrix row (s.orderEmbOfFin hs)).det)
    (hY : ∀ s : Finset (Fin m), ∀ hs : s.card=n,
      0 ≤ (Y.submatrix (s.orderEmbOfFin hs) col).det) :
    0 ≤ ((X*Y).submatrix row col).det ∧
    ((∃ (s : Finset (Fin m)) (hs : s.card=n),
        0 < (X.submatrix row (s.orderEmbOfFin hs)).det ∧
        0 < (Y.submatrix (s.orderEmbOfFin hs) col).det) →
      0 < ((X*Y).submatrix row col).det) := by
  classical
  let A := X.submatrix row (id : Fin m → Fin m)
  let B := Y.submatrix (id : Fin m → Fin m) col
  have E : A*B = (X*Y).submatrix row col := by
    ext i j
    simp [A,B,Matrix.mul_apply,Matrix.submatrix]
  let S := (Finset.univ : Finset (Fin m)).powersetCard n
  let T (s : Finset (Fin m)) :=
    if hs : s.card = n then
      (X.submatrix row (s.orderEmbOfFin hs)).det*(Y.submatrix (s.orderEmbOfFin hs) col).det
    else 0
  have HC : ((X*Y).submatrix row col).det = ∑ s ∈ S, T s := by
    rw [← E,CatalanSun.CauchyBinet.det_mul_eq_sum_minors]
    rfl
  have H (s : Finset (Fin m)) (hs : s∈S) : 0≤T s := by
    have hc : s.card=n := (Finset.mem_powersetCard.mp hs).2
    simpa [T,hc] using mul_nonneg (hX s hc) (hY s hc)
  rw [HC]
  refine ⟨Finset.sum_nonneg H,?_⟩
  rintro ⟨s,hs,hx,hy⟩
  have hm : s∈S := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs⟩
  have hpos : 0<T s := by simpa [T,hs] using mul_pos hx hy
  exact hpos.trans_le (Finset.single_le_sum H hm)

#print axioms sector_selected_product_det_sign

end Nuttall
