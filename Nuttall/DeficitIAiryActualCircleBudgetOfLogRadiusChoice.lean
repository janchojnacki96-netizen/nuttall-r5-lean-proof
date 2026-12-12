import Nuttall.DeficitIAiryD7Certificate
import Nuttall.DeficitID9ActualTwoRadiusBudget

/-! The actual D7 scalar budget on either manuscript radius.
The shared D9 rank threshold supplies the same positive damping slack
before the physical point or its coefficient is chosen. -/

noncomputable section

namespace Nuttall.DeficitI.Airy.Saddle

set_option autoImplicit false

set_option maxHeartbeats 1100000 in
theorem exists_actual_d7_circle_budget_of_log_radius_choice
    {κ c K W M : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hK : 0 ≤ K) (hW : 0 ≤ W) (hM : 0 ≤ M) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ (hq : 0 < q) (t : ℝ), 0 ≤ t → ∀ (hX : 0 < Real.pi*Real.exp (4*t)),
      let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
      ∀ ρ : ℝ, (ρ = 1/(Real.log (q:ℝ))^2 ∨ ρ = 1/(Real.log (q:ℝ))^3) →
        D7CircleBudget (q:ℝ) ρ κ ε c K W M := by
  let A := d7CircleConstant c K W M
  have hA : 0 ≤ A := by unfold A d7CircleConstant d7AuxConstant; positivity
  have hA2 : 0 ≤ 2*A := mul_nonneg (by norm_num) hA
  let β := min κ (κ/2)
  obtain ⟨hβ,Q,hQ,H⟩ :=
    exists_actual_d9_scalar_budget_of_log_radius_choice
      (cL:=κ) (cV:=κ) (Ap:=2*A) (Am:=2*A) (BL:=0) (BV:=0) (C₀:=1) (B₀:=1)
      hκ hκ hA2 le_rfl le_rfl
  refine ⟨Q,hQ,?_⟩
  intro q hqQ hq t ht hX ε ρ hRadius
  obtain ⟨hL,_,ha,hThr,hBig,_⟩ := H q hqQ hq t ht hX
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hLp : 0<Real.log (q:ℝ) := zero_lt_one.trans_le hL
  have hρ : 0<ρ := by
    rcases hRadius with h₂ | h₃
    · rw [h₂]
      exact div_pos zero_lt_one (pow_pos hLp 2)
    · rw [h₃]
      exact div_pos zero_lt_one (pow_pos hLp 3)
  have hJ : d9JumpConstant (2*A) (2*A) 0 0 = 2*A := by
    unfold d9JumpConstant
    simp only [max_self,max_eq_left hA2]
  have hBig' : 87178291200*((2*Real.sqrt 2)*(2*A)) ≤ (Real.log (q:ℝ))^2 := by
    simpa only [hJ,one_pow,mul_one] using hBig
  have hRoot : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hScale : (40320:ℝ) ≤ 87178291200*(2*Real.sqrt 2) := by
    linarith only [hRoot]
  have hSmall : 40320*(2*A) ≤ (Real.log (q:ℝ))^2 := by
    have h := mul_le_mul_of_nonneg_right hScale hA2
    exact (show 40320*(2*A) ≤ 87178291200*((2*Real.sqrt 2)*(2*A)) by
      simpa only [mul_assoc] using h).trans hBig'
  have hAbs := d7_manuscript_absorption (q:ℝ) ρ (κ*ε) β (2*A)
    hqR hL hβ hRadius ha hThr hSmall
  refine ⟨hqR,hρ,hc,hK,hW,hM,?_,?_⟩
  · simpa only [mul_assoc] using hAbs.1
  · have h := hAbs.2
    rw [show (2*A)/((q:ℝ)*ρ^2)=2*(A/((q:ℝ)*ρ^2)) by ring] at h
    linarith only [h]

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.exists_actual_d7_circle_budget_of_log_radius_choice
