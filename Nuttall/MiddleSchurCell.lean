import Nuttall.MiddleSchurCornerCriterion
import Nuttall.SchurComparisonCoupling
import Nuttall.SchurRestrictedBudget
import Nuttall.ShiftCriticalSplit

namespace Nuttall

open Polynomial
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-- All dimensional bounds in the Schur comparison are collected per
active theta mode. The only signed budget is the lower diagonal bound. -/
theorem shiftedMomentWronskian_pos_of_schurCell {l K : ℕ} {u : ℝ}
    (hu : 0 < u) (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hK : 1 ≤ K) (hactive : lastActiveTheta u = K)
    (Ob Pb Fb : ℕ → ℝ) {E₀ E₁ O P F G U S : ℝ} :
    let w := fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹
    let d := fun n : ℕ => thetaKnot n/u
    let A := fun n : ℕ => realMatrixSymmetricPart
      (shiftCore (2*l) (l+1) (d n) * shiftSignMatrix (l+1))
    let J := Finset.Icc 2 K
    ‖realMatrixSymmetricPart (correctedShiftCore (2*l) (l+1) u 0 *
      shiftSignMatrix (l+1))-1‖ ≤ E₀ →
    0 ≤ E₁ →
    (∑ n ∈ J, let s := shiftScale (d n)
       w n*(2*u/((2:ℝ)*l+1))*Real.sqrt ((1-d n)^2/(4*(1-s^2))+s^2/(1-s^2)^2)) ≤ E₁ →
    (∀ n ∈ J, ‖(A n).submatrix (fun i : SchurOpposite l => i.val)
      (fun i : SchurOpposite l => i.val)‖ ≤ Ob n) →
    (∀ n ∈ J, ‖(A n).submatrix (fun i : SchurSameOther l => i.val)
      (fun i : SchurSameOther l => i.val)‖ ≤ Pb n) →
    (∀ n ∈ J, 0 ≤ Fb n ∧
      (∑ i : Fin l, (shiftCoreSchurColumn l (d n) i)^2) ≤ (Fb n)^2) →
    (∑ n ∈ J, w n*Ob n) ≤ O →
    (∑ n ∈ J, w n*Pb n) ≤ P →
    (∑ n ∈ J, w n*Fb n) ≤ F →
    (u/((2:ℝ)*l+1))*Real.sqrt (Real.sqrt (Real.pi*((2:ℝ)*l+1)/32)) ≤ G →
    u/((2:ℝ)*l+1) ≤ U →
    S ≤ (∑ n ∈ J, w n*aeval ((d n)^2) (shiftedLegendre l)) →
    E₀+E₁+O < 1 → 0 < 1-(E₀+E₁)-P →
    U+E₁-S+(F+G)^2/(1-(E₀+E₁)-P) < 1 →
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  intro w d A J hE₀ hE₁ hE hOb hPb hFb hO hP hF hG hU hS htestO htestP htest
  let C := shiftSchurComparison (2*l) (l+1) K u
  let M := realMatrixSymmetricPart
    (correctedShiftCore (2*l) (l+1) u 0 * shiftSignMatrix (l+1))
  let b := fun i : SchurSameOther l => C i.val (Fin.last l)
  have he : C = M+∑ n ∈ J, w n • A n := shiftSchurComparison_eq_sum _ _ _ _
  have hw (n : ℕ) (_ : n ∈ J) : 0 ≤ w n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hg (n : ℕ) (hn : n ∈ J) : 0 < d n ∧ d n < 1 := by
    obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hn
    refine ⟨?_,(div_lt_one hu).2 ((thetaKnot_lt_iff n (by omega) u).2
      ((le_lastActiveTheta_iff (by omega : 0 < n) u).mp (by rwa [hactive])))⟩
    exact div_pos (div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (by norm_num)) hu
  have hb₀ : 0 ≤ (u/((2:ℝ)*l+1))*Real.sqrt (Real.sqrt (Real.pi*((2:ℝ)*l+1)/32)) :=
    by positivity
  have hF₀ : 0 ≤ ∑ n ∈ J, w n*Fb n :=
    Finset.sum_nonneg fun n hn => mul_nonneg (hw n hn) (hFb n hn).1
  apply shiftedMomentWronskian_pos_of_middleSchur_comparison
    (K:=K) (e:=E₀+E₁) (e₁:=E₁) (F:=F) (g₀:=G) (O:=O) (P:=P) hu hno
  · have H := norm_shiftSchurComparison_error_le_budget (k:=l+1) (M:=2*l) (by omega) hK hu.le hg
    rw [summedCorrectedShiftCore,activeThetaIndices_eq_Icc,hactive]
    apply H.trans
    unfold J w d at hE
    simpa only [show 2*l-2*(l+1-1) = 0 by omega,pow_zero,mul_one,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
      using hE
  · change ‖(C-E₁ • (1 : Matrix (Fin (l+1)) (Fin (l+1)) ℝ)).submatrix
      (fun i : SchurOpposite l => i.val) (fun i : SchurOpposite l => i.val)-1‖ ≤ _
    rw [he]
    exact (norm_restricted_schur_budget ⟨Subtype.val,Subtype.val_injective⟩ M J A w Ob
      hE₀ hE₁ hw hOb).trans (add_le_add le_rfl hO)
  · change ‖(C-E₁ • (1 : Matrix (Fin (l+1)) (Fin (l+1)) ℝ)).submatrix
      (fun i : SchurSameOther l => i.val) (fun i : SchurSameOther l => i.val)-1‖ ≤ _
    rw [he]
    exact (norm_restricted_schur_budget ⟨Subtype.val,Subtype.val_injective⟩ M J A w Pb
      hE₀ hE₁ hw hPb).trans (add_le_add le_rfl hP)
  · change b ⬝ᵥ b ≤ _
    apply (dotProduct_shiftSchurComparison_col_le (K:=K) hu.le Fb
      (fun n hn => (hFb n hn).1) (fun n hn => (hFb n hn).2)).trans
    apply pow_le_pow_left₀ (add_nonneg hb₀ hF₀)
    linarith only [hF,hG]
  · exact htestO
  · exact htestP
  · exact add_nonneg (hF₀.trans hF) (hb₀.trans hG)
  · exact lt_of_le_of_lt (by linarith only [hU,hS]) htest

#print axioms shiftedMomentWronskian_pos_of_schurCell

end Nuttall
