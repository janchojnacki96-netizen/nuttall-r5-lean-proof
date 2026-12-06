import Nuttall.MomentSectorTriangularReduction
import Nuttall.MomentSectorPrincipalPositive
import Nuttall.MomentSectorQuadraticCentering

namespace Nuttall

open Matrix Set

/-- Center the coefficients of a conjugate quadratic factor on the
integer band -1, 0, 1. -/
noncomputable def sectorQuadraticCentered (ρ θ : ℝ) (j : ℤ) : ℝ :=
  if j = -1 then 1 else if j = 0 then 2*ρ*Real.cos θ else if j = 1 then ρ^2 else 0

private theorem sectorQuadraticCentered_tridiagonal (ρ θ : ℝ) (n : ℕ) :
    (fun i j : Fin n => sectorQuadraticCentered ρ θ ((j.val:ℤ)-(i.val:ℤ))) =
      sectorTridiagonal (2*ρ*Real.cos θ) 1 (ρ^2) n := by
  ext i j
  rw [sectorTridiagonal_apply]
  by_cases h0 : i.val = j.val
  · have H : (j.val:ℤ)-(i.val:ℤ) = 0 := by omega
    simp [sectorQuadraticCentered,H,h0]
  by_cases h1 : i.val+1 = j.val
  · have H : (j.val:ℤ)-(i.val:ℤ) = 1 := by omega
    simp [sectorQuadraticCentered,H,h0,h1]
  by_cases hm : j.val+1 = i.val
  · have H : (j.val:ℤ)-(i.val:ℤ) = -1 := by omega
    simp [sectorQuadraticCentered,H,h0,h1,hm]
  have h₀ : (j.val:ℤ)-(i.val:ℤ) ≠ 0 := by omega
  have h₁ : (j.val:ℤ)-(i.val:ℤ) ≠ 1 := by omega
  have hn1 : (j.val:ℤ)-(i.val:ℤ) ≠ -1 := by omega
  simp [sectorQuadraticCentered,h₀,h₁,hn1,h0,h1,hm]

/-- Every selected minor through rank R of the centered conjugate
quadratic is nonnegative; a positive selected diagonal makes the
determinant strictly positive. -/
theorem sectorQuadraticCentered_minors {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    {R : ℕ} (hR : 1 ≤ R) (hangle : ((R:ℝ)+1)*θ < Real.pi) :
    ∀ n ≤ R, ∀ row col : Fin n → ℤ, StrictMono row → StrictMono col →
      0 ≤ (sectorTriangularSelectedMatrix (sectorQuadraticCentered ρ θ) row col).det ∧
      ((∀ i, 0<sectorQuadraticCentered ρ θ (col i-row i)) →
        0 < (sectorTriangularSelectedMatrix (sectorQuadraticCentered ρ θ) row col).det) := by
  have hRr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have htwo : 2*θ < Real.pi := (mul_le_mul_of_nonneg_right
    (by linarith only [hRr] : (2:ℝ) ≤ (R:ℝ)+1) hθ).trans_lt hangle
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith only [htwo]⟩
  apply sectorTriangularSelectedMatrix_det_sign R (sectorQuadraticCentered ρ θ)
  · intro j hj
    have a : j ≠ -1 := by intro h; subst j; norm_num at hj
    have b : j ≠ 0 := by intro h; subst j; norm_num at hj
    have c : j ≠ 1 := by intro h; subst j; norm_num at hj
    simp [sectorQuadraticCentered,a,b,c]
  · intro j
    unfold sectorQuadraticCentered
    split_ifs
    · norm_num
    · exact mul_nonneg (by positivity) hcos
    · exact sq_nonneg _
    · exact le_rfl
  · intro n hn
    rw [sectorQuadraticCentered_tridiagonal]
    apply sectorTridiagonal_principal_pos hρ hθ n
    have H : (n:ℝ) ≤ R := by exact_mod_cast hn
    have H' : (n:ℝ)+1 ≤ (R:ℝ)+1 := by linarith only [H]
    exact (mul_le_mul_of_nonneg_right H' hθ).trans_lt hangle

#print axioms sectorQuadraticCentered_minors

end Nuttall
