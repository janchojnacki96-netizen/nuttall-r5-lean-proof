import Nuttall.MomentSectorQuadraticFactorMinors

namespace Nuttall

open Matrix

private theorem sectorQuadraticCentered_eq_upperToeplitz (ρ θ : ℝ)
    {N : ℕ} (i j : Fin N) :
    upperToeplitz N (sectorQuadraticCoefficients ρ θ) i j =
      sectorQuadraticCentered ρ θ ((j.val:ℤ)-(i.val:ℤ)-1) := by
  change (if i ≤ j then sectorQuadraticCoefficients ρ θ (j.val-i.val) else 0) = _
  by_cases h : i ≤ j
  · rw [if_pos h]
    have hn : i.val ≤ j.val := h
    by_cases h0 : j.val-i.val = 0
    · have H : (j.val:ℤ)-(i.val:ℤ)-1 = -1 := by omega
      simp [sectorQuadraticCentered,sectorQuadraticCoefficients,h0,H]
    by_cases h1 : j.val-i.val = 1
    · have H : (j.val:ℤ)-(i.val:ℤ)-1 = 0 := by omega
      simp [sectorQuadraticCentered,sectorQuadraticCoefficients,h1,H]
    by_cases h2 : j.val-i.val = 2
    · have H : (j.val:ℤ)-(i.val:ℤ)-1 = 1 := by omega
      simp [sectorQuadraticCentered,sectorQuadraticCoefficients,h2,H]
    have h3 : 3 ≤ j.val-i.val := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h3
    have H0 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ -1 := by omega
    have H1 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ 0 := by omega
    have H2 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ 1 := by omega
    rw [hk,Nat.add_comm 3 k]
    simp [sectorQuadraticCentered,sectorQuadraticCoefficients,H0,H1,H2]
  · have hn : ¬ i.val ≤ j.val := h
    have H0 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ -1 := by omega
    have H1 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ 0 := by omega
    have H2 : (j.val:ℤ)-(i.val:ℤ)-1 ≠ 1 := by omega
    simp [sectorQuadraticCentered,h,H0,H1,H2]

/-- Recover the conjugate quadratic factor in the original (unshifted)
upper Toeplitz convention. In particular its selected minors are
nonnegative up to rank R under the paper's sector condition. -/
theorem sectorQuadraticToeplitz_minors {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    {R : ℕ} (hR : 1 ≤ R) (hangle : ((R:ℝ)+1)*θ < Real.pi)
    {n N : ℕ} (hn : n ≤ R)
    {row col : Fin n → Fin N} (hr : StrictMono row) (hc : StrictMono col) :
    let A := (upperToeplitz N (sectorQuadraticCoefficients ρ θ)).submatrix row col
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
    exact_mod_cast H
  have H : (upperToeplitz N (sectorQuadraticCoefficients ρ θ)).submatrix row col =
      sectorTriangularSelectedMatrix (sectorQuadraticCentered ρ θ) r c := by
    ext i j
    rw [Matrix.submatrix_apply,sectorQuadraticCentered_eq_upperToeplitz]
    change sectorQuadraticCentered ρ θ (((col j).val:ℤ)-((row i).val:ℤ)-1) =
      sectorQuadraticCentered ρ θ (((col j).val:ℤ)-(((row i).val:ℤ)+1))
    congr 1
    omega
  dsimp only
  rw [H]
  exact sectorQuadraticCentered_minors hρ hθ hR hangle n hn r c hr' hc'

#print axioms sectorQuadraticToeplitz_minors

end Nuttall
