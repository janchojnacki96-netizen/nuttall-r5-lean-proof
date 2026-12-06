import Nuttall.SectorCauchyBinet.ToeplitzLimit
import Mathlib.LinearAlgebra.Matrix.Block

namespace Nuttall

open Matrix Filter
open scoped Topology

/-- The selected principal minor of an upper triangular Toeplitz
factor is one when its zeroth coefficient is one. -/
theorem sectorUpperToeplitz_principal_one {r m : ℕ} (a : ℕ → ℝ)
    (ha : a 0 = 1) (p : Fin r → Fin m) (hp : StrictMono p) :
    ((upperToeplitz m a).submatrix p p).det = 1 := by
  let A := (upperToeplitz m a).submatrix p p
  have H : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    exact if_neg (not_le_of_gt (hp hij))
  change A.det = 1
  rw [Matrix.det_of_isUpperTriangular H]
  have hD (i : Fin r) : A i i = 1 := by simp [A,upperToeplitz,ha]
  simp [hD]

/-- At each moving step all selected diagonal entries of the factor
are its coefficient at index one. After the prescribed shift is
reached the path stays put at unit diagonal determinants. -/
theorem sectorToeplitzRectangular_pos_of_factor_limit {r m shift : ℕ}
    (hsize : r+shift ≤ m) (factor a : ℕ → ℕ → ℝ) (aLimit : ℕ → ℝ)
    (h₀ : ∀ j, factor j 0 = 1)
    (h₁ : ∀ j < shift, 0 < factor j 1)
    (hfac : ∀ j (row col : Fin r → Fin m), StrictMono row → StrictMono col →
      let A := (upperToeplitz m (factor j)).submatrix row col
      0 ≤ A.det ∧ ((∀ i, 0 < A i i) → 0 < A.det))
    (hprod : ∀ k, sectorMatrixPrefix (fun j => upperToeplitz m (factor j)) k =
      upperToeplitz m (a k))
    (hlim : ∀ j, Tendsto (fun k => a k j) atTop (𝓝 (aLimit j))) :
    let row (i : Fin r) : Fin m := ⟨i.val,by have := i.isLt; omega⟩
    let col (i : Fin r) : Fin m := ⟨i.val+shift,by have := i.isLt; omega⟩
    0 < ((upperToeplitz m aLimit).submatrix row col).det := by
  let path (k : ℕ) (i : Fin r) : Fin m :=
    ⟨i.val+min k shift,by have hi := i.isLt; have hk := min_le_right k shift; omega⟩
  have hp (k : ℕ) : StrictMono (path k) := by
    intro i j hij
    change i.val+min k shift < j.val+min k shift
    exact Nat.add_lt_add_right hij _
  have hs (k : ℕ) (hk : shift ≤ k) : path k = path shift := by
    funext i
    apply Fin.ext
    simp [path,min_eq_right hk]
  have hm (k : ℕ) (hk : k < shift) :
      0 < ((upperToeplitz m (factor k)).submatrix (path k) (path (k+1))).det := by
    apply (hfac k _ _ (hp k) (hp (k+1))).2
    intro i
    have Hk : min k shift = k := min_eq_left hk.le
    have Hk1 : min (k+1) shift = k+1 := min_eq_left (Nat.succ_le_of_lt hk)
    have hle : path k i ≤ path (k+1) i := by
      change i.val+min k shift ≤ i.val+min (k+1) shift
      rw [Hk,Hk1]
      omega
    have Hd : (path (k+1) i).val-(path k i).val = 1 := by
      change i.val+min (k+1) shift-(i.val+min k shift) = 1
      rw [Hk,Hk1]
      omega
    simp only [Matrix.submatrix_apply,upperToeplitz,Matrix.of_apply,if_pos hle,Hd]
    exact h₁ k hk
  have W := sectorToeplitzMinor_pos_of_stationary_factor_path
    (fun j => upperToeplitz m (factor j)) (fun k row col hr hc => (hfac k row col hr hc).1)
    path hp shift hs
    (fun k _ => sectorUpperToeplitz_principal_one _ (h₀ k) _ (hp shift)) hm a aLimit hprod hlim
  simpa [path] using W

#print axioms sectorToeplitzRectangular_pos_of_factor_limit

end Nuttall
