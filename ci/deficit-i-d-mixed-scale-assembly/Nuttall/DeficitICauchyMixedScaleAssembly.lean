import Nuttall.DeficitICauchyContourAssembly

/-! Mixed-scale block bounds for the finite Hilbert direct sum.
Treat the long pieces as a fixed second index family; there is no
assumption on how the blocks were constructed. -/

namespace Nuttall.DeficitI

variable {H F : Type*} [Fintype H] [Fintype F] {E : H ⊕ F → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]

/-- The short family may have cardinality of order 1/ρ but every
block involving the fixed family may cost order 1/ρ. The resulting
bound retains the manuscript power ρ⁻². -/
theorem cauchyContourAssemble_norm_le_mixed_scale
    (K : CauchyContourBlocks E) {ρ A D B : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hB : 0 ≤ B)
    (hH : (Fintype.card H : ℝ) ≤ A/ρ)
    (hF : (Fintype.card F : ℝ) ≤ D)
    (hHH : ∀ i j : H, ‖K (.inl i) (.inl j)‖ ≤ B)
    (hHF : ∀ (i : H) (j : F), ‖K (.inl i) (.inr j)‖ ≤ B/ρ)
    (hFH : ∀ (i : F) (j : H), ‖K (.inr i) (.inl j)‖ ≤ B/ρ)
    (hFF : ∀ i j : F, ‖K (.inr i) (.inr j)‖ ≤ B/ρ) :
    ‖cauchyContourAssemble K‖ ≤ B*(A+D)^2/ρ^2 := by
  let w : H ⊕ F → ℝ := Sum.elim (fun _ => ρ) (fun _ => 1)
  let C := B/ρ^2
  have hC : 0 ≤ C := div_nonneg hB (sq_nonneg ρ)
  have hCρ : C*ρ = B/ρ := by
    dsimp only [C]
    field_simp [hρ.ne'] <;> ring
  have hCρρ : C*ρ*ρ = B := by
    rw [hCρ, div_mul_cancel₀ _ hρ.ne']
  have hBC : B/ρ ≤ C := by
    rw [← hCρ]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hρ1 hC
  have hw (i : H ⊕ F) : 0 ≤ w i := by
    cases i with
    | inl i => exact hρ.le
    | inr i => exact zero_le_one
  have hblock (i j : H ⊕ F) : ‖K i j‖ ≤ C*w i*w j := by
    rcases i with i|i <;> rcases j with j|j
    · simpa only [w, Sum.elim_inl, hCρρ] using hHH i j
    · simpa only [w, Sum.elim_inl, Sum.elim_inr, mul_one, hCρ] using hHF i j
    · simpa only [w, Sum.elim_inl, Sum.elim_inr, mul_one, hCρ] using hFH i j
    · simpa only [w, Sum.elim_inr, mul_one] using (hFF i j).trans hBC
  have hsum0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  have hsum : (∑ i, w i) ≤ A+D := by
    have hshort : (Fintype.card H : ℝ)*ρ ≤ A := (le_div_iff₀ hρ).1 hH
    simpa only [Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using add_le_add hshort hF
  have hsq : (∑ i, w i)^2 ≤ (A+D)^2 :=
    (sq_le_sq₀ hsum0 (hsum0.trans hsum)).2 hsum
  calc
    ‖cauchyContourAssemble K‖ ≤ ∑ i, ∑ j, ‖K i j‖ :=
      cauchyContourAssemble_norm_le_sum K
    _ ≤ ∑ i, ∑ j, C*w i*w j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hblock i j
    _ = ∑ i, (C*w i)*(∑ j, w j) := by simp_rw [Finset.mul_sum]
    _ = (∑ i, C*w i)*(∑ j, w j) := by rw [Finset.sum_mul]
    _ = C*(∑ i, w i)^2 := by rw [← Finset.mul_sum, pow_two, mul_assoc]
    _ ≤ C*(A+D)^2 := mul_le_mul_of_nonneg_left hsq hC
    _ = _ := by dsimp only [C]; ring

end Nuttall.DeficitI
