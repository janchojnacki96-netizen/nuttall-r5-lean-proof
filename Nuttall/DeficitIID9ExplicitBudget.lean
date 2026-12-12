import Nuttall.DeficitID9QuantitativeGate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Nuttall.DeficitI

noncomputable section

set_option autoImplicit false

/-- A direct quadratic exponential absorption.
    No prescribed logarithmic radius. -/
theorem d9_absorb_of_quadratic_size
    {q ρ a : ℝ}
    (hq : 0 < q)
    (hρ : 0 < ρ)
    (ha : 0 ≤ a)
    (hsize : 2 ≤ q*a^2*ρ^(3/2:ℝ)) :
    q*ρ^(3/2:ℝ) *
      Real.exp (-(q*a*ρ^(3/2:ℝ))) ≤ 1 := by

  let s : ℝ := ρ^(3/2:ℝ)

  have hs : 0 < s :=
    Real.rpow_pos_of_pos hρ _

  have hx : 0 ≤ q*a*s :=
    mul_nonneg (mul_nonneg hq.le ha) hs.le

  have hTaylor :=
    Real.pow_div_factorial_le_exp
      (q*a*s) hx 2

  norm_num [Nat.factorial] at hTaylor

  have hsize' : 2 ≤ q*a^2*s := hsize

  have hmul :=
    mul_le_mul_of_nonneg_right hsize'
      (mul_nonneg hq.le hs.le)

  have hpow : q*s ≤ (q*a*s)^2/2 := by
    nlinarith only [hmul]

  have hE : q*s ≤ Real.exp (q*a*s) :=
    hpow.trans hTaylor

  change q*s*Real.exp (-(q*a*s)) ≤ 1

  rw [Real.exp_neg, ← div_eq_mul_inv]

  exact (div_le_one (Real.exp_pos _)).2 hE

/-- Reuse the checked scalar D9 contraction
    with arbitrary positive rho. -/
theorem d9_scalar_budget_of_explicit
    {q ρ aL aV Ap Am BL BV C8 : ℝ}
    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hAp : 0 ≤ Ap)
    (hBL : 0 ≤ BL)
    (hBV : 0 ≤ BV)
    (haL : 0 ≤ aL)
    (haV : 0 ≤ aV)
    (hsizeL : 2 ≤ q*aL^2*ρ^(3/2:ℝ))
    (hsizeV : 2 ≤ q*aV^2*ρ^(3/2:ℝ))
    (hsize :
      2*Real.sqrt 2*C8*
        d9JumpConstant Ap Am BL BV ≤ q*ρ^4) :
    D9ScalarBudget q ρ aL aV Ap Am BL BV C8 := by

  have hC :
      0 ≤ d9JumpConstant Ap Am BL BV :=
    hAp.trans
      ((le_max_left Ap Am).trans
        (le_max_left
          (max Ap Am) (max BL BV)))

  have hAL :=
    d9_absorb_of_quadratic_size
      hq hρ haL hsizeL

  have hAV :=
    d9_absorb_of_quadratic_size
      hq hρ haV hsizeV

  refine ⟨hq,hρ,hC,?_,?_⟩

  · intro x hx

    exact
      d9_four_jump_bound
        q ρ aL aV Ap Am BL BV x
        hq hρ hBL hBV hAL hAV hx

  · exact
      d9_contraction_half
        q ρ C8
        (d9JumpConstant Ap Am BL BV)
        hq hρ hsize

/-- The actual Part II radius. The denominator
    q*epsilon^32 is exposed explicitly. -/
theorem firstMode_d9_budget_eps8
    {q ε aL aV Ap Am BL BV C8 : ℝ}
    (hq : 0 < q)
    (he : 0 < ε)
    (hAp : 0 ≤ Ap)
    (hBL : 0 ≤ BL)
    (hBV : 0 ≤ BV)
    (haL : 0 ≤ aL)
    (haV : 0 ≤ aV)
    (hsizeL :
      2 ≤ q*aL^2*(ε^8)^(3/2:ℝ))
    (hsizeV :
      2 ≤ q*aV^2*(ε^8)^(3/2:ℝ))
    (hsize :
      2*Real.sqrt 2*C8*
        d9JumpConstant Ap Am BL BV
          ≤ q*ε^32) :
    D9ScalarBudget q (ε^8)
      aL aV Ap Am BL BV C8 := by

  apply d9_scalar_budget_of_explicit
    hq (pow_pos he 8)
    hAp hBL hBV haL haV hsizeL hsizeV

  rw [← pow_mul]

  norm_num

  exact hsize

end
end Nuttall.DeficitII
