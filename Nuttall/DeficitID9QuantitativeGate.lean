import Nuttall.DeficitIAiryUniformMatching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitI

open Airy.Saddle

noncomputable section

/-- Maximum of the four physical jump constants. -/
def d9JumpConstant
    (Ap Am BL BV : ℝ) : ℝ :=
  max (max Ap Am) (max BL BV)

/-- Hilbert-row multiplier budget.
The factor √2 comes from the verified
D7-to-D8 row-norm adapter. -/
def d9RowBudget (q ρ C : ℝ) : ℝ :=
  Real.sqrt 2 * (C/(q*ρ^2))

/-- The four physical jump bounds.

aL is the lens damping coefficient.
aV is the vertical damping coefficient,
including epsilon and any loss from
absorbing polynomial weight growth. -/
def d9FourJumpBounds
    (q ρ aL aV Ap Am BL BV x : ℝ) : Prop :=

  x ≤ Ap/(q*ρ^2) ∨

  x ≤ Am/(q*ρ^2) ∨

  x ≤ (BL/Real.sqrt ρ) *
    Real.exp (-(q*aL*ρ^(3/2 : ℝ))) ∨

  x ≤ (BV/Real.sqrt ρ) *
    Real.exp (-(q*aV*ρ^(3/2 : ℝ)))

/-- Arithmetic conversion of a previously
absorbed exponential to the circle scale. -/
theorem d9_exp_jump_absorb
    (q ρ a B : ℝ)
    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hB : 0 ≤ B)

    (habs :
      q*ρ^(3/2 : ℝ) *
        Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤ 1) :

    (B/Real.sqrt ρ) *
      Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤
        B/(q*ρ^2) := by

  have hp :
      0 < ρ^(3/2 : ℝ) :=
    Real.rpow_pos_of_pos hρ _

  have hs : 0 < Real.sqrt ρ :=
    Real.sqrt_pos.mpr hρ

  have he :
      Real.exp (-(q*a*ρ^(3/2 : ℝ))) ≤
        1/(q*ρ^(3/2 : ℝ)) := by

    apply (le_div_iff₀ (mul_pos hq hp)).2

    simpa only [mul_comm] using habs

  have hpow :
      Real.sqrt ρ * ρ^(3/2 : ℝ) =
        ρ^2 := by

    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_add hρ]

    norm_num

  calc
    _ ≤ (B/Real.sqrt ρ) *
          (1/(q*ρ^(3/2 : ℝ))) :=

      mul_le_mul_of_nonneg_left he
        (div_nonneg hB hs.le)

    _ = _ := by

      rw [← hpow]

      field_simp [hq.ne', hp.ne', hs.ne']
        <;> ring

/-- Combine the four physical estimates
by a maximum, not by their sum. -/
theorem d9_four_jump_bound
    (q ρ aL aV Ap Am BL BV x : ℝ)

    (hq : 0 < q)
    (hρ : 0 < ρ)
    (hBL : 0 ≤ BL)
    (hBV : 0 ≤ BV)

    (habsL :
      q*ρ^(3/2 : ℝ) *
        Real.exp (-(q*aL*ρ^(3/2 : ℝ))) ≤ 1)

    (habsV :
      q*ρ^(3/2 : ℝ) *
        Real.exp (-(q*aV*ρ^(3/2 : ℝ))) ≤ 1)

    (hcase :
      d9FourJumpBounds
        q ρ aL aV Ap Am BL BV x) :

    x ≤ d9JumpConstant Ap Am BL BV /
      (q*ρ^2) := by

  let C := d9JumpConstant Ap Am BL BV

  have hp : Ap ≤ C :=
    (le_max_left Ap Am).trans
      (le_max_left (max Ap Am) (max BL BV))

  have hm : Am ≤ C :=
    (le_max_right Ap Am).trans
      (le_max_left (max Ap Am) (max BL BV))

  have hl : BL ≤ C :=
    (le_max_left BL BV).trans
      (le_max_right (max Ap Am) (max BL BV))

  have hv : BV ≤ C :=
    (le_max_right BL BV).trans
      (le_max_right (max Ap Am) (max BL BV))

  have hd : 0 ≤ q*ρ^2 :=
    by positivity

  unfold d9FourJumpBounds at hcase

  rcases hcase with h | h | h | h

  · exact h.trans
      (div_le_div_of_nonneg_right hp hd)

  · exact h.trans
      (div_le_div_of_nonneg_right hm hd)

  · exact
      (h.trans
        (d9_exp_jump_absorb
          q ρ aL BL hq hρ hBL habsL)).trans
      (div_le_div_of_nonneg_right hl hd)

  · exact
      (h.trans
        (d9_exp_jump_absorb
          q ρ aV BV hq hρ hBV habsV)).trans
      (div_le_div_of_nonneg_right hv hd)

/-- Exact sufficient scalar condition
for contraction with margin 1/2.

No Cauchy operator is constructed here. -/
theorem d9_contraction_half
    (q ρ C8 C : ℝ)
    (hq : 0 < q)
    (hρ : 0 < ρ)

    (hsize :
      2*Real.sqrt 2*C8*C ≤ q*ρ^4) :

    (C8/ρ^2)*d9RowBudget q ρ C ≤ 1/2 := by

  unfold d9RowBudget

  calc
    _ = (Real.sqrt 2*C8*C)/(q*ρ^4) := by

      field_simp [hq.ne', hρ.ne']
        <;> ring

    _ ≤ 1/2 := by

      apply (div_le_iff₀
        (by positivity : 0 < q*ρ^4)).2

      nlinarith only [hsize]

/-- Common quantitative fourth-power budget
for both manuscript radii.

14! = 87178291200.

This is a sufficient explicit threshold,
not an optimized numerical threshold. -/
theorem d9_manuscript_fourth_power_budget
    (q ρ T : ℝ)
    (hq : 0 < q)
    (hL : 1 ≤ Real.log q)

    (hradius :
      ρ = 1/(Real.log q)^2 ∨
      ρ = 1/(Real.log q)^3)

    (hlarge :
      87178291200*T ≤ (Real.log q)^2) :

    T ≤ q*ρ^4 := by

  let L : ℝ := Real.log q

  have hLp : 0 < L := by
    change 0 < Real.log q
    linarith

  change 87178291200*T ≤ L^2 at hlarge

  obtain ⟨hlo, _⟩ :=
    d7_manuscript_radius_bounds
      L ρ hL hradius

  have hTaylor :
      L^14/87178291200 ≤ q := by

    have H :=
      Real.pow_div_factorial_le_exp L hLp.le 14

    norm_num [Nat.factorial] at H

    simpa only [L, Real.exp_log hq] using H

  have hT12 : T*L^12 ≤ q := by

    have H :
        (T*L^12)*87178291200 ≤ L^14 := by

      calc
        _ = L^12*(87178291200*T) := by ring

        _ ≤ L^12*L^2 :=
          mul_le_mul_of_nonneg_left
            hlarge (by positivity)

        _ = _ := by ring

    exact
      ((le_div_iff₀
        (by norm_num :
          (0 : ℝ) < 87178291200)).2 H).trans hTaylor

  have hρ4 :
      (1/L^3)^4 ≤ ρ^4 :=

    pow_le_pow_left₀
      (by positivity) hlo 4

  calc
    T ≤ q/L^12 :=
      (le_div_iff₀
        (by positivity : 0 < L^12)).2 hT12

    _ = q*(1/L^3)^4 := by

      field_simp [hLp.ne'] <;> ring

    _ ≤ _ :=
      mul_le_mul_of_nonneg_left hρ4 hq.le

/-- Exact damping inputs obtained from the
manuscript lower bound on epsilon.

Both geometric damping constants remain
explicit hypotheses. -/
theorem d9_manuscript_damping_lower
    (L b κL κV ε : ℝ)
    (hL : 1 ≤ L)
    (hb : 0 < b)
    (hκL : b ≤ κL)
    (hκV : b ≤ κV)
    (hε : 1/L ≤ ε) :

    b/L ≤ κL ∧ b/L ≤ κV*ε := by

  have hLp : 0 < L := by linarith

  constructor

  · calc
      b/L ≤ b := by

        apply (div_le_iff₀ hLp).2

        simpa using
          mul_le_mul_of_nonneg_left hL hb.le

      _ ≤ _ := hκL

  · calc
      b/L = b*(1/L) := by ring

      _ ≤ _ :=
        mul_le_mul hκV hε
          (by positivity)
          (hb.le.trans hκV)

/-- Scalar certificate for the D9 gate.

The four-way jump coverage is supplied later
by the actual physical contour. -/
structure D9ScalarBudget
    (q ρ aL aV Ap Am BL BV C8 : ℝ) : Prop where

  hq : 0 < q
  hρ : 0 < ρ

  hC : 0 ≤ d9JumpConstant Ap Am BL BV

  matrix_bound :
    ∀ x : ℝ,

      d9FourJumpBounds
        q ρ aL aV Ap Am BL BV x →

      x ≤ d9JumpConstant Ap Am BL BV /
        (q*ρ^2)

  half :
    (C8/ρ^2) *
      d9RowBudget q ρ
        (d9JumpConstant Ap Am BL BV) ≤ 1/2

/-- The manuscript parameter regimes imply
the full quantitative scalar gate.

Reuse the already verified D7 exponential
absorption twice, without reproving it. -/
theorem d9_scalar_budget_of_manuscript
    (q ρ aL aV Ap Am BL BV C8 b : ℝ)

    (hq : 0 < q)
    (hL : 1 ≤ Real.log q)
    (hb : 0 < b)

    (hAp : 0 ≤ Ap)
    (hBL : 0 ≤ BL)
    (hBV : 0 ≤ BV)

    (hradius :
      ρ = 1/(Real.log q)^2 ∨
      ρ = 1/(Real.log q)^3)

    (haL : b/Real.log q ≤ aL)
    (haV : b/Real.log q ≤ aV)

    (hthreshold :
      40320 ≤ b*Real.log q)

    (hlarge :
      87178291200 *
        (2*Real.sqrt 2*C8*
          d9JumpConstant Ap Am BL BV)
          ≤ (Real.log q)^2) :

    D9ScalarBudget
      q ρ aL aV Ap Am BL BV C8 := by

  let C := d9JumpConstant Ap Am BL BV

  have hC : 0 ≤ C :=
    hAp.trans
      ((le_max_left Ap Am).trans
        (le_max_left (max Ap Am) (max BL BV)))

  obtain ⟨hlo, _⟩ :=
    d7_manuscript_radius_bounds
      (Real.log q) ρ hL hradius

  have hρ : 0 < ρ :=

    (show 0 < 1/(Real.log q)^3 by
      positivity).trans_le hlo

  have hzero :
      40320*(0 : ℝ) ≤ (Real.log q)^2 := by

    simpa only [mul_zero] using
      sq_nonneg (Real.log q)

  have hAL :=
    (d7_manuscript_absorption
      q ρ aL b 0
      hq hL hb hradius haL
      hthreshold hzero).1

  have hAV :=
    (d7_manuscript_absorption
      q ρ aV b 0
      hq hL hb hradius haV
      hthreshold hzero).1

  have hsize :=
    d9_manuscript_fourth_power_budget
      q ρ (2*Real.sqrt 2*C8*C)
      hq hL hradius hlarge

  refine ⟨hq, hρ, hC, ?_, ?_⟩

  · intro x hx

    exact d9_four_jump_bound
      q ρ aL aV Ap Am BL BV x
      hq hρ hBL hBV hAL hAV hx

  · exact d9_contraction_half
      q ρ C8 C hq hρ hsize

end

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d9_exp_jump_absorb
#print axioms Nuttall.DeficitI.d9_four_jump_bound
#print axioms Nuttall.DeficitI.d9_contraction_half
#print axioms Nuttall.DeficitI.d9_manuscript_fourth_power_budget
#print axioms Nuttall.DeficitI.d9_manuscript_damping_lower
#print axioms Nuttall.DeficitI.d9_scalar_budget_of_manuscript

