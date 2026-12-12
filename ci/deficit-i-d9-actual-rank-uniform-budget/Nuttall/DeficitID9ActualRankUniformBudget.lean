import Nuttall.DeficitID9QuantitativeGate
import Nuttall.DeficitIMellinSaddleClearance

/-! Uniform first-order D9 arithmetic for the actual Lambert
normalization at X=π exp(4t). Geometric damping and jump constants
are fixed before the rank. The D9 slack β is not the physical height.
No jump estimate, boundary trace or representation is assumed true
outside the separately supplied geometric bounds. -/

noncomputable section

namespace Nuttall.DeficitI

set_option autoImplicit false

set_option maxHeartbeats 900000 in
/-- The D8 matrix prefactor is C₀² B₀; the factor ρ⁻² remains in the
matrix certificate. Here cL and cV are fixed positive coefficients
for the physical lens and for the vertical exponent before ε. -/
theorem exists_actual_firstOrder_d9_scalar_budget
    {cL cV Ap Am BL BV C₀ B₀ : ℝ}
    (hcL : 0 < cL) (hcV : 0 < cV) (hAp : 0 ≤ Ap) (hBL : 0 ≤ BL) (hBV : 0 ≤ BV) :
    let β := min cL (cV/2)
    0 < β ∧ ∃ Q : ℕ, 0 < Q ∧
      ∀ q : ℕ, Q ≤ q → ∀ (hq : 0<q) (t : ℝ), 0 ≤ t →
        ∀ (hX : 0 < Real.pi*Real.exp (4*t)),
        let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
        let ρ := 1/(Real.log (q:ℝ))^2
        let aL := cL
        let aV := cV*ε
        1 ≤ Real.log (q:ℝ) ∧
        β/Real.log (q:ℝ) ≤ aL ∧ β/Real.log (q:ℝ) ≤ aV ∧
        40320 ≤ β*Real.log (q:ℝ) ∧
        87178291200*(2*Real.sqrt 2*(C₀^2*B₀)*d9JumpConstant Ap Am BL BV)
          ≤ (Real.log (q:ℝ))^2 ∧
        D9ScalarBudget (q:ℝ) ρ aL aV Ap Am BL BV (C₀^2*B₀) := by
  intro β
  have hβ : 0 < β := lt_min hcL (by positivity)
  have hβL : β ≤ cL := min_le_left _ _
  have hβV : β ≤ cV/2 := min_le_right _ _
  let B := 87178291200*(2*Real.sqrt 2*(C₀^2*B₀)*d9JumpConstant Ap Am BL BV)
  let m := max 1 (max (40320/β) B)
  obtain ⟨Qε,hQε,hLower⟩ := mellinW_inv_mul_log_eventually (κ := (1/2 : ℝ)) (by norm_num)
  obtain ⟨Qℓ,hQℓ⟩ := exists_nat_gt (Real.exp m)
  refine ⟨hβ,max Qε Qℓ,hQε.trans_le (le_max_left _ _),?_⟩
  intro q hqMin hq t ht hX ε ρ aL aV
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  let ℓ := Real.log (q:ℝ)
  have hQℓq : (Qℓ:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast ((le_max_right Qε Qℓ).trans hqMin : Qℓ≤q)
  have hlog : m ≤ ℓ := by
    have H := Real.log_le_log (Real.exp_pos m) (hQℓ.le.trans hQℓq)
    simpa only [Real.log_exp] using H
  have hL : 1 ≤ ℓ := (le_max_left _ _).trans hlog
  have hLp : 0 < ℓ := zero_lt_one.trans_le hL
  have hπ : Real.pi ≤ Real.pi*Real.exp (4*t) :=
    le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp (by linarith only [ht]))
  have hε : (1/2:ℝ) ≤ ε*ℓ := hLower q ((le_max_left _ _).trans hqMin) hq hX hπ
  have hε' : 1/ℓ ≤ ε/(1/2:ℝ) := by
    apply (div_le_div_iff₀ hLp (by norm_num : (0:ℝ)<1/2)).mpr
    simpa only [one_mul] using hε
  have hk := d9_manuscript_damping_lower ℓ β cL (cV/2) (ε/(1/2)) hL hβ hβL hβV hε'
  have haL : β/ℓ ≤ aL := hk.1
  have haV : β/ℓ ≤ aV := by
    change β/ℓ ≤ cV*ε
    calc
      β/ℓ ≤ (cV/2)*(ε/(1/2)) := hk.2
      _ = cV*ε := by ring
  have hThr : 40320 ≤ β*ℓ := by
    have hs : 40320/β ≤ ℓ :=
      (le_max_left (40320/β) B).trans ((le_max_right _ _).trans hlog)
    simpa only [mul_comm] using (div_le_iff₀ hβ).mp hs
  have hLarge : B ≤ ℓ^2 := by
    have hs : B ≤ ℓ := (le_max_right (40320/β) B).trans ((le_max_right _ _).trans hlog)
    have hSq : ℓ ≤ ℓ^2 := by
      simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left hL hLp.le
    exact hs.trans hSq
  refine ⟨hL,haL,haV,hThr,hLarge,?_⟩
  exact d9_scalar_budget_of_manuscript (q:ℝ) ρ aL aV Ap Am BL BV (C₀^2*B₀) β
    hqR hL hβ hAp hBL hBV (Or.inl rfl) haL haV hThr hLarge

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_firstOrder_d9_scalar_budget
