import Nuttall.DeficitIICDLogModelError
import Nuttall.DeficitIIRemainderAsymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII
noncomputable section
set_option autoImplicit false

theorem c208_scale_pow_five {q : ℝ} (hq : 0 < q) :
    (c11Scale q)^5 = q⁻¹ := by
  unfold c11Scale
  rw [← Real.rpow_natCast,← Real.rpow_mul hq.le]
  norm_num
  rw [Real.rpow_neg_one]

/-- Supply the kernel-error rate consumed by the all-orders C11
remainder. Both sources of entry error are retained, and the same
enlarged logarithmic cap also bounds the physical matrix entries. -/
theorem c208_cd_comparison_c11_input
    (A B : Matrix (Fin 2) (Fin 2) ℂ) {q P η : ℝ}
    (hq : 1 ≤ q) (hP : 1 ≤ P) (hη : η ≤ P/q)
    (hB : ∀ i j, ‖B i j‖ ≤ P)
    (hAB : ∀ i j, ‖A i j-B i j‖ ≤ 24*P^5/q+2*(η+η)*‖B i j‖) :
    (∀ i j, ‖A i j‖ ≤ 29*P^5) ∧ (∀ i j, ‖B i j‖ ≤ 29*P^5) ∧
    ∀ i j, ‖A i j-B i j‖ ≤ (28*P^5)*(c11Scale q)^5 := by
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hP5 : P ≤ P^5 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hP (by norm_num : 1 ≤ (5:ℕ)))
  have hP2 : P^2 ≤ P^5 := pow_le_pow_right₀ hP (by norm_num)
  have he (i j : Fin 2) : ‖A i j-B i j‖ ≤ 28*P^5/q := by
    have ht : 2*(η+η)*‖B i j‖ ≤ (4*(P/q))*P := by
      exact mul_le_mul (by linarith only [hη]) (hB i j)
        (norm_nonneg _) (by positivity)
    have ht' : (4*(P/q))*P ≤ 4*P^5/q := by
      calc
        _ = 4*P^2/q := by ring
        _ ≤ _ := (div_le_div_iff_of_pos_right hq₀).2
          (mul_le_mul_of_nonneg_left hP2 (by norm_num))
    exact (hAB i j).trans ((add_le_add le_rfl (ht.trans ht')).trans_eq (by ring))
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [show A i j=(A i j-B i j)+B i j by ring]
    have hdiv : 28*P^5/q ≤ 28*P^5 := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hq)
    exact (norm_add_le _ _).trans
      ((add_le_add ((he i j).trans hdiv) ((hB i j).trans hP5)).trans_eq (by ring))
  · intro i j
    exact (hB i j).trans (hP5.trans (by nlinarith only [pow_nonneg hP₀ 5]))
  · intro i j
    rw [c208_scale_pow_five hq₀,← div_eq_mul_inv]
    exact he i j

end
end Nuttall.DeficitII
