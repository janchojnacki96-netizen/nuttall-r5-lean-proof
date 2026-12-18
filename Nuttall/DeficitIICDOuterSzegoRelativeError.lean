import Nuttall.DeficitIICDOuterSzegoScalar

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI OuterModel CurvedQuarterRoot
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity
noncomputable section
set_option autoImplicit false

/-- On both physical nodes the exact outer kernel differs from
the log-model kernel by a single scalar correction. This estimate
is relative, includes coincident nodes, and does not lose a disk radius. -/
theorem c206_literal_outer_kernel_relative_error
    (a b d : ℝ) (χ : ℝ → ℝ) (w z : ℂ) {ηw ηz : ℝ} :
    let E := szegoExponent a b χ (deriv χ) (firstModeLog d)
    let g₀ := fun v : ℂ => (7/4:ℂ)*Complex.log v
    let E₀ := szegoExponent a b χ (deriv χ) g₀
    let N := fun v i => firstModeOuterValueB16 a b d χ v i 0
    let N₀ := fun v i => outerModel (szegoInfinity a b χ (deriv χ) g₀)
      (curvedGamma a b χ v) (exp (E₀ v)) i 0
    (w=z → DifferentiableAt ℂ E w ∧ DifferentiableAt ℂ E₀ w) →
    (w=z → ∀ i : Fin 2, DifferentiableAt ℂ (fun v => outer0 (curvedGamma a b χ v) i 0) w) →
    ‖E w-E₀ w‖ ≤ ηw → ‖E z-E₀ z‖ ≤ ηz → ηw+ηz ≤ 1 →
    ‖cdColumnKernel N w z-cdColumnKernel N₀ w z‖ ≤
      2*(ηw+ηz)*‖cdColumnKernel N₀ w z‖ := by
  intro E g₀ E₀ N N₀ hE hcore hw hz hη
  have ha : cdColumnKernel N w z =
      (exp (E w))⁻¹*(exp (E z))⁻¹*
        cdColumnKernel (fun v i => outer0 (curvedGamma a b χ v) i 0) w z :=
    c205_outer_column_kernel _ _ _ w z (szegoInfinity_ne_zero _ _ _ _ _)
      (fun he => ⟨(hE he).1.cexp,exp_ne_zero _⟩) hcore
  have h₀ : cdColumnKernel N₀ w z =
      (exp (E₀ w))⁻¹*(exp (E₀ z))⁻¹*
        cdColumnKernel (fun v i => outer0 (curvedGamma a b χ v) i 0) w z :=
    c205_outer_column_kernel _ _ _ w z (szegoInfinity_ne_zero _ _ _ _ _)
      (fun he => ⟨(hE he).2.cexp,exp_ne_zero _⟩) hcore
  let t := -((E w-E₀ w)+(E z-E₀ z))
  have ht : ‖t‖ ≤ ηw+ηz := by
    dsimp [t]
    rw [norm_neg]
    exact (norm_add_le _ _).trans (add_le_add hw hz)
  have heq : cdColumnKernel N w z = exp t*cdColumnKernel N₀ w z := by
    rw [ha,h₀]
    simp only [← Complex.exp_neg,← Complex.exp_add]
    rw [← mul_assoc,← Complex.exp_add]
    have hphase : -E w+ -E z = t+(-E₀ w+ -E₀ z) := by
      dsimp [t]
      ring
    rw [hphase]
  rw [heq,← sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((Complex.norm_exp_sub_one_le (ht.trans hη)).trans
      (mul_le_mul_of_nonneg_left ht (by norm_num))) (norm_nonneg _)

end
end Nuttall.DeficitII
