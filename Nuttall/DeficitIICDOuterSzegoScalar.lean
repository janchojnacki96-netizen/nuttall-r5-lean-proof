import Nuttall.DeficitIICDDiagonal
import Nuttall.DeficitIIFirstModeVerticalSzego
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Nuttall.DeficitII
open Complex Nuttall.DeficitI OuterModel JumpAlgebra
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity CurvedQuarterRoot
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- All dependence on the derivative of the pointwise Szegő
scalar cancels in the diagonal CD entry. The constant diagonal
gauge cancels even off the diagonal. -/
theorem c205_cd_column_diagonal_gauge_scalar
    (U : ℂ → Fin 2 → ℂ) (s : ℂ → ℂ) (α w z : ℂ) (hα : α ≠ 0)
    (hs : w=z → DifferentiableAt ℂ s w)
    (hU : w=z → ∀ i, DifferentiableAt ℂ (fun v => U v i) w) :
    cdColumnKernel (fun v (i : Fin 2) =>
      if i=0 then α*(s v*U v i) else α⁻¹*(s v*U v i)) w z =
      s w*s z*cdColumnKernel U w z := by
  by_cases hwz : w=z
  · subst z
    have d0 : deriv (fun v => α*(s v*U v 0)) w =
        α*(deriv s w*U w 0+s w*deriv (fun v => U v 0) w) := by
      exact (((hs rfl).hasDerivAt.mul (hU rfl 0).hasDerivAt).const_mul α).deriv
    have d1 : deriv (fun v => α⁻¹*(s v*U v 1)) w =
        α⁻¹*(deriv s w*U w 1+s w*deriv (fun v => U v 1) w) := by
      exact (((hs rfl).hasDerivAt.mul (hU rfl 1).hasDerivAt).const_mul α⁻¹).deriv
    simp only [cdColumnKernel,if_pos rfl,if_true,cdColumnDet,zero_ne_one,one_ne_zero,if_false,d0,d1]
    field_simp [hα] <;> ring
  · simp only [cdColumnKernel,if_neg hwz,cdColumnDet,if_pos rfl,if_true,one_ne_zero,if_false]
    field_simp [hα,sub_ne_zero.mpr (Ne.symm hwz)] <;> ring

/-- Exact scalar dependence of the model CD kernel, including
coincident nodes. No bound on a derivative of the Szegő scalar is
required; the infinity normalization drops out completely. -/
theorem c205_outer_column_kernel
    (α : ℂ) (g D : ℂ → ℂ) (w z : ℂ) (hα : α ≠ 0)
    (hD : w=z → DifferentiableAt ℂ D w ∧ D w ≠ 0)
    (hcore : w=z → ∀ i : Fin 2, DifferentiableAt ℂ (fun v => outer0 (g v) i 0) w) :
    cdColumnKernel (fun v i => outerModel α (g v) (D v) i 0) w z =
      (D w)⁻¹*(D z)⁻¹*cdColumnKernel (fun v i => outer0 (g v) i 0) w z := by
  have heq : (fun v i => outerModel α (g v) (D v) i 0) =
      fun v (i : Fin 2) =>
        if i=0 then α*((D v)⁻¹*outer0 (g v) i 0)
        else α⁻¹*((D v)⁻¹*outer0 (g v) i 0) := by
    funext v i
    fin_cases i <;>
      simp [outerModel,JumpAlgebra.gaugeInv,JumpAlgebra.gauge,Matrix.mul_apply,
        Matrix.vecMul_apply_eq_sum,Fin.sum_univ_two,mul_comm,mul_left_comm,mul_assoc]
  rw [heq]
  exact c205_cd_column_diagonal_gauge_scalar _ _ α w z hα
    (fun h => (hD h).1.inv (hD h).2) hcore

end
end Nuttall.DeficitII
