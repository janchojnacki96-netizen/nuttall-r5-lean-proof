import Nuttall.LimitTwoCriticalFamily
import Nuttall.LimitTwoMonicBorder
import Nuttall.LimitTwoBorderIdentification

/-! The monic coefficient formula needed to use the critical operator in §7. -/
namespace Nuttall.LimitTwo

open Set Matrix

private theorem numerator_eq_transpose_border (f y : ℝ → ℝ) (q : ℕ) (t : ℝ) :
    (Matrix.of fun i j : Fin (q+1) =>
      iteratedDeriv i.val (splice (fun j => iteratedDeriv j f) q (fun _ => y) j.val) t) =
      (monicJetBorder (hankelJet q f t) (hankelJetNext q f t) y t).transpose.submatrix
        (fixedLast q) (fixedLast q) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [monicJetBorder, hankelJet, hankelJetNext, splice, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply, Nat.add_comm]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

/-- At each point where the base Wronskian is nonzero, the operator
equals the highest derivative minus a real linear combination of lower
derivatives. The coefficients are the solution of the Hankel system. -/
theorem jetOp_monic_coefficients (f y : ℝ → ℝ) (q : ℕ) (t : ℝ)
    (hA : wronskian f q t ≠ 0) :
    jetOp (fun j => iteratedDeriv j f) q y t =
      iteratedDeriv q y t -
        ∑ i : Fin q, ((hankelJet q f t)⁻¹ *ᵥ hankelJetNext q f t) i * iteratedDeriv i.val y t := by
  have hA' : (hankelJet q f t).det ≠ 0 := hA
  unfold jetOp
  rw [prefixWronskian_iteratedDeriv]
  unfold prefixWronskian familyWronskian
  rw [numerator_eq_transpose_border, Matrix.det_submatrix_equiv_self, Matrix.det_transpose,
    monicJetBorder_det _ _ _ _ hA']
  exact mul_div_cancel_left₀ _ hA

#print axioms jetOp_monic_coefficients

end Nuttall.LimitTwo
