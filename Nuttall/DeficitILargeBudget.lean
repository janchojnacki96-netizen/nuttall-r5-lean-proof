import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitI

/-- Exact uniform budget for the large-X region.

    B = 17/50, A₀ = 1400.

    The first conclusion is precisely the hbudget
    required by the common-slice-scale argument.

    The second controls the sum over p coordinates.
-/
theorem large_tail_budget_1400
    {q p : ℕ} {X : ℝ}
    (hq : 12 ≤ q)
    (hrank : 3*p ≤ 4*q)
    (hX : 1400*(q:ℝ) ≤ X) :
    (Real.exp
        (12*(q:ℝ)*(1+17/50) -
          X*Real.exp (4*(17/50:ℝ))) ≤
      (1/(8*(q:ℝ))) *
        (Real.exp
          (-18*(q:ℝ)-Real.exp (4/3)*X)/3))
    ∧
    ((p:ℝ)*(1/(8*(q:ℝ))) ≤ (1/6:ℝ)) := by

  have hqR : (12:ℝ) ≤ (q:ℝ) := by
    exact_mod_cast hq

  have hq0 : 0 < (q:ℝ) := by
    linarith only [hqR]

  have hX0 : 0 ≤ X := by
    linarith only [hqR, hX]

  -- Strict separation between the two exponential scales.
  have hdelta :
      (2/75:ℝ) ≤
        Real.exp (4*(17/50:ℝ)) -
          Real.exp (4/3) := by
    rw [show 4*(17/50:ℝ) = 4/3+2/75
      by norm_num, Real.exp_add]

    have hbase : 1 ≤ Real.exp (4/3:ℝ) :=
      Real.one_le_exp (by norm_num)

    have hinc :
        (2/75:ℝ) ≤ Real.exp (2/75)-1 := by
      linarith only [Real.add_one_le_exp (2/75:ℝ)]

    calc
      (2/75:ℝ) = 1*(2/75) := by ring
      _ ≤ Real.exp (4/3)*(2/75) :=
        mul_le_mul_of_nonneg_right
          hbase (by norm_num)
      _ ≤ Real.exp (4/3)*
          (Real.exp (2/75)-1) :=
        mul_le_mul_of_nonneg_left
          hinc (Real.exp_nonneg _)
      _ = _ := by ring

  let Elo : ℝ :=
    -18*(q:ℝ)-Real.exp (4/3)*X

  let Ehi : ℝ :=
    12*(q:ℝ)*(1+17/50) -
      X*Real.exp (4*(17/50:ℝ))

  -- Exact subtraction of the exponents.
  have hdiff :
      Ehi-Elo =
        (852/25:ℝ)*(q:ℝ) -
          (Real.exp (4*(17/50:ℝ)) -
            Real.exp (4/3))*X := by
    dsimp [Ehi,Elo]
    ring

  have hDX :=
    mul_le_mul_of_nonneg_right hdelta hX0

  have hAX :=
    mul_le_mul_of_nonneg_left hX
      (show 0 ≤ (2/75:ℝ) by norm_num)

  -- Keep the exact numerical margin.
  have hmargin :
      Ehi-Elo ≤ -(244/75:ℝ)*(q:ℝ) := by
    rw [hdiff]
    nlinarith only [hDX,hAX]

  have hE : Ehi ≤ Elo-2*(q:ℝ) := by
    linarith only [hmargin,hqR]

  -- exp(2q) >= 2q² >= 24q.
  have hquad :=
    Real.pow_div_factorial_le_exp
      (2*(q:ℝ))
      (by positivity) 2

  norm_num [Nat.factorial] at hquad

  have hqmul :
      0 ≤ ((q:ℝ)-12)*(q:ℝ) :=
    mul_nonneg
      (by linarith only [hqR])
      hq0.le

  have h24 :
      24*(q:ℝ) ≤ Real.exp (2*(q:ℝ)) := by
    nlinarith only [hquad,hqmul]

  have hdecay :
      Real.exp (-(2*(q:ℝ))) ≤
        1/(24*(q:ℝ)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le
      (by positivity) h24

  -- This is precisely the requested hbudget.
  have hbudget :
      Real.exp Ehi ≤
        (1/(8*(q:ℝ)))*(Real.exp Elo/3) := by
    calc
      _ ≤ Real.exp (Elo-2*(q:ℝ)) :=
        Real.exp_le_exp.mpr hE

      _ = Real.exp Elo *
          Real.exp (-(2*(q:ℝ))) := by
        rw [sub_eq_add_neg, Real.exp_add]

      _ ≤ Real.exp Elo *
          (1/(24*(q:ℝ))) :=
        mul_le_mul_of_nonneg_left
          hdecay (Real.exp_nonneg _)

      _ = _ := by
        field_simp [hq0.ne'] <;> ring

  -- The coordinate union costs at most p/(8q).
  have hrankR :
      3*(p:ℝ) ≤ 4*(q:ℝ) := by
    exact_mod_cast hrank

  have hrankBudget :
      (p:ℝ)*(1/(8*(q:ℝ))) ≤ (1/6:ℝ) := by
    calc
      _ = (p:ℝ)/(8*(q:ℝ)) := by
        simp only [div_eq_mul_inv, one_mul]
      _ ≤ (1/6:ℝ) :=
        (div_le_iff₀
          (show 0 < 8*(q:ℝ) by positivity)).2
          (by linarith only [hrankR])

  exact ⟨hbudget, hrankBudget⟩


end Nuttall.DeficitI
