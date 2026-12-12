import Nuttall.DeficitID9ActualRankUniformBudget

/-! The damping and arithmetic thresholds for the actual Mellin
normalization are chosen before the rank and work at either manuscript
radius. Retain the existing first-order source and its public API. -/

noncomputable section

namespace Nuttall.DeficitI

set_option autoImplicit false

/-- A common rank threshold for the actual exterior rate `cV * ε` and
either logarithmic radius. The contour labels and jump constants are
supplied unchanged by the caller. -/
theorem exists_actual_d9_scalar_budget_of_log_radius_choice
    {cL cV Ap Am BL BV C₀ B₀ : ℝ}
    (hcL : 0 < cL) (hcV : 0 < cV)
    (hAp : 0 ≤ Ap) (hBL : 0 ≤ BL) (hBV : 0 ≤ BV) :
    let β := min cL (cV/2)
    0 < β ∧ ∃ Q : ℕ, 0 < Q ∧
      ∀ q : ℕ, Q ≤ q → ∀ (hq : 0 < q) (t : ℝ), 0 ≤ t →
        ∀ (hX : 0 < Real.pi*Real.exp (4*t)),
        let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
        let aV := cV*ε
        1 ≤ Real.log (q:ℝ) ∧
        β/Real.log (q:ℝ) ≤ cL ∧ β/Real.log (q:ℝ) ≤ aV ∧
        40320 ≤ β*Real.log (q:ℝ) ∧
        87178291200*(2*Real.sqrt 2*(C₀^2*B₀)*d9JumpConstant Ap Am BL BV)
          ≤ (Real.log (q:ℝ))^2 ∧
        ∀ ρ : ℝ, (ρ = 1/(Real.log (q:ℝ))^2 ∨ ρ = 1/(Real.log (q:ℝ))^3) →
          D9ScalarBudget (q:ℝ) ρ cL aV Ap Am BL BV (C₀^2*B₀) := by
  intro β
  obtain ⟨hβ,Q,hQ,H⟩ :=
    exists_actual_firstOrder_d9_scalar_budget
      (cL:=cL) (cV:=cV) (Ap:=Ap) (Am:=Am) (BL:=BL) (BV:=BV) (C₀:=C₀) (B₀:=B₀)
      hcL hcV hAp hBL hBV
  refine ⟨hβ,Q,hQ,?_⟩
  intro q hqMin hq t ht hX ε aV
  obtain ⟨hL,haL,haV,hThreshold,hLarge,_⟩ := H q hqMin hq t ht hX
  refine ⟨hL,haL,haV,hThreshold,hLarge,?_⟩
  intro ρ hRadius
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  exact d9_scalar_budget_of_manuscript (q:ℝ) ρ cL aV Ap Am BL BV (C₀^2*B₀) β
    hqR hL hβ hAp hBL hBV hRadius haL haV hThreshold hLarge

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_d9_scalar_budget_of_log_radius_choice
