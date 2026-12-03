import Nuttall.MomentSectorTriangularReduction
import Nuttall.UpperToeplitzConvolution
import Mathlib.LinearAlgebra.Matrix.Block

namespace Nuttall

open Matrix

def sectorLinearCoefficients (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => ρ
  | _ => 0

def sectorLinearCentered (ρ : ℝ) (j : ℤ) : ℝ :=
  if j = -1 then 1 else if j = 0 then ρ else 0

private theorem sectorLinearCentered_principal {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    0 < (Matrix.det (fun i j : Fin n => sectorLinearCentered ρ ((j.val:ℤ)-(i.val:ℤ)))) := by
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => sectorLinearCentered ρ ((j.val:ℤ)-(i.val:ℤ))
  have hl : A.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    have H₀ : (j.val:ℤ)-(i.val:ℤ) ≠ 0 := by omega
    have H₁ : (j.val:ℤ)-(i.val:ℤ) ≠ -1 := by omega
    simp [A,sectorLinearCentered,H₀,H₁]
  change 0 < A.det
  rw [Matrix.det_of_isLowerTriangular A hl]
  simpa [A,sectorLinearCentered] using pow_pos hρ n

private theorem sectorLinearCentered_entry_eq (ρ : ℝ) {N : ℕ} (i j : Fin N) :
    upperToeplitz N (sectorLinearCoefficients ρ) i j =
      sectorLinearCentered ρ ((j.val:ℤ)-(i.val:ℤ)-1) := by
  change (if i ≤ j then sectorLinearCoefficients ρ (j.val-i.val) else 0) = _
  by_cases h : i ≤ j
  · rw [if_pos h]
    have hn : i.val ≤ j.val := h
    by_cases h0 : j.val-i.val = 0
    · have H : (j.val:ℤ)-(i.val:ℤ)-1 = -1 := by omega
      simp [sectorLinearCentered,sectorLinearCoefficients,h0,H]
    by_cases h1 : j.val-i.val = 1
    · have H : (j.val:ℤ)-(i.val:ℤ)-1 = 0 := by omega
      simp [sectorLinearCentered,sectorLinearCoefficients,h1,H]
    have h2 : 2 ≤ j.val-i.val := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h2
    have H0 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ -1 := by omega
    have H1 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ 0 := by omega
    rw [hk,Nat.add_comm 2 k]
    simp [sectorLinearCentered,sectorLinearCoefficients,H0,H1]
  · have hn : ¬ i.val ≤ j.val := h
    have H0 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ -1 := by omega
    have H1 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ 0 := by omega
    simp [sectorLinearCentered,h,H0,H1]

/-- A positive real linear factor has nonnegative selected minors at
every order. A positive selected diagonal makes the minor strict. -/
theorem sectorLinearToeplitz_minors {ρ : ℝ} (hρ : 0 < ρ)
    {n N : ℕ} {row col : Fin n → Fin N} (hr : StrictMono row) (hc : StrictMono col) :
    let A := (upperToeplitz N (sectorLinearCoefficients ρ)).submatrix row col
    0 ≤ A.det ∧ ((∀ i, 0 < A i i) → 0 < A.det) := by
  let r (i : Fin n) : ℤ := ((row i).val:ℤ)+1
  let c (i : Fin n) : ℤ := (col i).val
  have hr' : StrictMono r := by
    intro i j hij
    have H : (row i).val < (row j).val := hr hij
    dsimp [r]
    omega
  have hc' : StrictMono c := by
    intro i j hij
    have H : (col i).val < (col j).val := hc hij
    dsimp [c]
    omega
  have H : (upperToeplitz N (sectorLinearCoefficients ρ)).submatrix row col =
      sectorTriangularSelectedMatrix (sectorLinearCentered ρ) r c := by
    ext i j
    rw [Matrix.submatrix_apply,sectorLinearCentered_entry_eq]
    change sectorLinearCentered ρ (((col j).val:ℤ)-((row i).val:ℤ)-1) =
      sectorLinearCentered ρ (((col j).val:ℤ)-(((row i).val:ℤ)+1))
    congr 1
    omega
  dsimp only
  rw [H]
  apply sectorTriangularSelectedMatrix_det_sign n (sectorLinearCentered ρ) _ _ _ n le_rfl r c hr' hc'
  · intro j hj
    have a : j ≠ -1 := by intro h; subst j; norm_num at hj
    have b : j ≠ 0 := by intro h; subst j; norm_num at hj
    simp [sectorLinearCentered,a,b]
  · intro j
    unfold sectorLinearCentered
    split_ifs
    · norm_num
    · exact hρ.le
    · exact le_rfl
  · intro k _
    exact sectorLinearCentered_principal hρ k

#print axioms sectorLinearToeplitz_minors

end Nuttall
