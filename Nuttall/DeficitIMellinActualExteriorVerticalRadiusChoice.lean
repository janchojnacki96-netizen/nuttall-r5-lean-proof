import Nuttall.DeficitIMellinActualExteriorVerticalAbsorption

/-! The signed physical exterior jump needs the same `k = c*(q*ε)`
at either manuscript radius. The geometry, calibrated labels and
`L²` jump theorem are unchanged. -/

noncomputable section
namespace Nuttall.DeficitI

set_option autoImplicit false

namespace PhysicalVerticalOuterBound

/-- The cubic radius needs the eighth Taylor term, rather than the
sixth term in the unchanged first-order absorption lemma. -/
theorem verticalOuter_absorption_budget_log_cubed_radius
    {q ε c κ θ : ℝ} (hq : 0 < q) (hl : 1 ≤ Real.log q) (hc : 0 < c) (hκ : 0 < κ)
    (he : κ ≤ ε*Real.log q) (hlarge : 40320*max 4 θ/(c*κ) ≤ Real.log q) :
    let k := c*(q*ε)
    let ρ := 1/(Real.log q)^3
    4 ≤ k ∧ θ ≤ k*ρ^2 := by
  intro k ρ
  let ℓ := Real.log q
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hl
  have he' : κ/ℓ ≤ ε := (div_le_iff₀ hℓ).mpr he
  have H := Real.pow_div_factorial_le_exp ℓ hℓ.le 8
  norm_num at H
  rw [show Real.exp ℓ = q from Real.exp_log hq] at H
  have hqL : ℓ/40320 ≤ q/ℓ^7 := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    nlinarith only [H]
  have hT : max 4 θ ≤ (c*κ)*(ℓ/40320) := by
    have H' := (div_le_iff₀ (mul_pos hc hκ)).mp hlarge
    nlinarith only [H']
  have hb : (c*κ)*(q/ℓ^7) ≤ k*ρ^2 := by
    calc
      _ = c*q*(κ/ℓ)*ρ^2 := by
        change (c*κ)*(q/ℓ^7) = c*q*(κ/ℓ)*(1/ℓ^3)^2
        field_simp [hℓ.ne'] <;> ring
      _ ≤ c*q*ε*ρ^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) (sq_nonneg _)
      _ = _ := by unfold k; ring
  have hbudget := hT.trans ((mul_le_mul_of_nonneg_left hqL (mul_nonneg hc.le hκ.le)).trans hb)
  have hk : 0 ≤ k := by
    have he₀ := (div_pos hκ hℓ).le.trans he'
    unfold k
    positivity
  have hℓ3 : 1 ≤ ℓ^3 := by
    simpa only [one_pow] using
      (pow_le_pow_left₀ (show 0 ≤ (1:ℝ) from zero_le_one) (show 1 ≤ ℓ from hl) 3)
  have hρ₁ : ρ ≤ 1 := (div_le_one (by positivity : 0 < ℓ^3)).mpr hℓ3
  have hρ₂ : ρ^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by unfold ρ; positivity) hρ₁ 2
  exact ⟨(le_max_left (4:ℝ) θ).trans (hbudget.trans (mul_le_of_le_one_right hk hρ₂)),
    (le_max_right (4:ℝ) θ).trans hbudget⟩

end PhysicalVerticalOuterBound

open PhysicalVerticalOuterBound

/-- Scalar part of the actual vertical absorption constructor. Keep
its exact physical `c` and `θ` as inputs, with one cutoff before
rank, height, and either choice of the native radius. -/
theorem exists_actual_exterior_vertical_absorption_of_log_radius_choice
    {c θ : ℝ} (hc : 0 < c) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ q : ℕ, Q ≤ q →
      ∀ (hq : 0 < q) (t : ℝ), 0 ≤ t → ∀ (hX : 0 < thetaScale t),
      let ε := (mellinW q (thetaScale t) hq hX)⁻¹
      ∀ ρ : ℝ, (ρ = 1/(Real.log (q:ℝ))^2 ∨ ρ = 1/(Real.log (q:ℝ))^3) →
        let k := c*((q:ℝ)*ε)
        0 < ρ ∧ ρ ≤ 1 ∧ 4 ≤ k ∧ θ ≤ k*ρ^2 := by
  let κ := (1/2:ℝ)
  have hκ : 0 < κ := by norm_num [κ]
  have hκ₁ : κ < 1 := by norm_num [κ]
  obtain ⟨Qε,hQε,Hε⟩ := mellinW_inv_mul_log_eventually hκ₁
  let m := max 1 (max (720*max 4 θ/(c*κ)) (40320*max 4 θ/(c*κ)))
  obtain ⟨Qℓ,hQℓ⟩ := exists_nat_gt (Real.exp m)
  refine ⟨max Qε Qℓ,hQε.trans_le (le_max_left _ _),?_⟩
  intro q hqMin hq t ht hX ε ρ hrad
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hqℓ : (Qℓ:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast ((le_max_right Qε Qℓ).trans hqMin : Qℓ ≤ q)
  have hlog : m ≤ Real.log (q:ℝ) := by
    have H := Real.log_le_log (Real.exp_pos m) (hQℓ.le.trans hqℓ)
    simpa only [Real.log_exp] using H
  let ℓ := Real.log (q:ℝ)
  have hl : 1 ≤ ℓ := (le_max_left _ _).trans hlog
  have hl₀ : 0 < ℓ := zero_lt_one.trans_le hl
  have hπ : Real.pi ≤ thetaScale t := by
    unfold thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith only [ht]))
  have he : κ ≤ ε*ℓ := Hε q ((le_max_left _ _).trans hqMin) hq hX hπ
  have hT₂ : 720*max 4 θ/(c*κ) ≤ ℓ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
  have hT₃ : 40320*max 4 θ/(c*κ) ≤ ℓ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
  have hr (j : ℕ) : 0 < 1/ℓ^j ∧ 1/ℓ^j ≤ 1 := by
    have hPow : 1 ≤ ℓ^j := by
      simpa only [one_pow] using (pow_le_pow_left₀ (show 0 ≤ (1:ℝ) from zero_le_one) hl j)
    exact ⟨div_pos zero_lt_one (pow_pos hl₀ _),(div_le_one (pow_pos hl₀ _)).mpr hPow⟩
  rcases hrad with rfl | rfl
  · exact ⟨(hr 2).1,(hr 2).2,verticalOuter_absorption_budget_log_radius hqR hl hc hκ he hT₂⟩
  · exact ⟨(hr 3).1,(hr 3).2,verticalOuter_absorption_budget_log_cubed_radius hqR hl hc hκ he hT₃⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.PhysicalVerticalOuterBound.verticalOuter_absorption_budget_log_cubed_radius
#print axioms Nuttall.DeficitI.exists_actual_exterior_vertical_absorption_of_log_radius_choice
