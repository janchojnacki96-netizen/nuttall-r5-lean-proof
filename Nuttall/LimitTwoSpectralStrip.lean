import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith

namespace Nuttall.LimitTwo

open scoped BigOperators

/-- The spectral strip of §9 follows from the coordinate of largest
modulus. A real diagonal does not contribute to the imaginary part;
at most two off-diagonal entries are bounded by `R`. This does not
assume normality, symmetry, or a bound on the real diagonal. -/
theorem abs_im_le_of_two_neighbors {ι : Type*} [Fintype ι]
    (adj : ι → Finset ι) (hcard : ∀ i, (adj i).card ≤ 2)
    (diag : ι → ℝ) (off : ι → ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hoff : ∀ i j, j ∈ adj i → ‖off i j‖ ≤ R)
    {ρ : ℂ} (v : ι → ℂ) (hv : v ≠ 0)
    (heq : ∀ i, (ρ - (diag i : ℂ)) * v i = ∑ j ∈ adj i, off i j * v j) :
    |ρ.im| ≤ 2 * R := by
  classical
  have hnz : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨j,hj⟩ := hnz
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun k => ‖v k‖) ⟨j,Finset.mem_univ _⟩
  have hi : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hmax _ (Finset.mem_univ _))
  have hrim : |ρ.im| ≤ ‖ρ - (diag i : ℂ)‖ := by
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (ρ - (diag i : ℂ))
  apply le_of_mul_le_mul_right _ hi
  calc
    |ρ.im| * ‖v i‖ ≤ ‖ρ - (diag i : ℂ)‖ * ‖v i‖ :=
      mul_le_mul_of_nonneg_right hrim hi.le
    _ = ‖(ρ - (diag i : ℂ)) * v i‖ := (Complex.norm_mul _ _).symm
    _ ≤ ∑ j ∈ adj i, ‖off i j * v j‖ := by
      rw [heq i]
      exact norm_sum_le _ _
    _ ≤ ∑ j ∈ adj i, R * ‖v i‖ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [Complex.norm_mul]
      exact mul_le_mul (hoff i j hj) (hmax j (Finset.mem_univ _)) (norm_nonneg _) hR
    _ = (↑(adj i).card : ℝ) * (R * ‖v i‖) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * R * ‖v i‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i) (mul_nonneg hR hi.le)

#print axioms abs_im_le_of_two_neighbors

end Nuttall.LimitTwo
