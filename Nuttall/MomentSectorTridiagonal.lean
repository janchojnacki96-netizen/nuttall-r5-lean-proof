import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

namespace Nuttall

open Matrix

/-- Add one last row and column to a tridiagonal chain, keeping its
diagonal, lower-band, and upper-band coefficients separate. -/
def sectorAppendPath {R : Type*} [Zero R] {n : ℕ}
    (d lower upper : R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n.succ) (Fin n.succ) R :=
  fun i j =>
    Fin.lastCases (Fin.lastCases d (fun k : Fin n => if k.val+1=n then lower else 0) j)
      (fun i => Fin.lastCases (if i.val+1=n then upper else 0) (fun j => M i j) j) i

private theorem sectorAppendPath_tail {R : Type*} [Zero R] {n : ℕ}
    (d lower upper : R) (M : Matrix (Fin n) (Fin n) R) :
    (sectorAppendPath d lower upper M).submatrix Fin.castSucc Fin.castSucc = M := by
  ext i j
  simp [sectorAppendPath]

private theorem sectorAppendPath_minor {R : Type*} [CommRing R] {n : ℕ}
    (d lower upper : R) (M : Matrix (Fin n.succ) (Fin n.succ) R) :
    ((sectorAppendPath d lower upper M).submatrix Fin.castSucc
      (Fin.succAbove (Fin.castSucc (Fin.last n)))).det =
      upper*(M.submatrix Fin.castSucc Fin.castSucc).det := by
  let B := (sectorAppendPath d lower upper M).submatrix Fin.castSucc
    (Fin.succAbove (Fin.castSucc (Fin.last n)))
  have hlast : B (Fin.last n) (Fin.last n) = upper := by simp [B,sectorAppendPath]
  have hzero (i : Fin n) : B i.castSucc (Fin.last n) = 0 := by
    simp [B,sectorAppendPath]
    grind
  have hminor : B.submatrix Fin.castSucc Fin.castSucc =
      M.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    simp [B,sectorAppendPath]
  change B.det=_
  simp [Matrix.det_succ_column B (Fin.last n),Fin.sum_univ_castSucc,hlast,hzero,hminor]

theorem sectorAppendPath_det {R : Type*} [CommRing R] {n : ℕ}
    (d lower upper : R) (M : Matrix (Fin n.succ) (Fin n.succ) R) :
    (sectorAppendPath d lower upper M).det =
      d*M.det-lower*upper*(M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row (sectorAppendPath d lower upper M) (Fin.last _),Fin.sum_univ_castSucc]
  simp only [sectorAppendPath,sectorAppendPath_tail,Fin.lastCases_last,Fin.lastCases_castSucc,
    Fin.val_last,Fin.val_castSucc,Fin.succAbove_last]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [ite_eq_left (by rfl),sectorAppendPath_minor,Fin.val_last,Odd.neg_one_pow ⟨n,by ring⟩,
      Even.neg_one_pow ⟨n+1,rfl⟩]
    ring
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by rw [Fin.val_last]; omega)))]
    ring

/-- The order-indexed path matrix, recursively cut at its last row
and column. -/
def sectorTridiagonal {R : Type*} [Zero R] (d lower upper : R) :
    (n : ℕ) → Matrix (Fin n) (Fin n) R
  | 0 => 0
  | n+1 => sectorAppendPath d lower upper (sectorTridiagonal d lower upper n)

theorem sectorTridiagonal_det_succ_succ {R : Type*} [CommRing R] (d lower upper : R) (n : ℕ) :
    (sectorTridiagonal d lower upper (n+2)).det =
      d*(sectorTridiagonal d lower upper (n+1)).det -
        lower*upper*(sectorTridiagonal d lower upper n).det := by
  rw [sectorTridiagonal,sectorAppendPath_det]
  have H := sectorAppendPath_tail d lower upper (sectorTridiagonal d lower upper n)
  change (sectorTridiagonal d lower upper (n+1)).submatrix Fin.castSucc Fin.castSucc = _ at H
  rw [H]

#print axioms sectorTridiagonal_det_succ_succ

end Nuttall
