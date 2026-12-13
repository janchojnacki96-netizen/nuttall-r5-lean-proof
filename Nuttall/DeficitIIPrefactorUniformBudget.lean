import Nuttall.DeficitIISaddlePrefactorLiteral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex

noncomputable section

def d24PLower (B : ℝ) : ℝ :=
  ((1/2)*(1/(24*B^2))) /
    Real.sqrt (3*Real.pi/B)

def d24PUpper (B : ℝ) : ℝ :=
  (2*(9/(8*B^2))) /
    Real.sqrt (Real.pi/B)

def d24LogBudget (B : ℝ) : ℝ :=
  max |Real.log (d24PLower B)|
      |Real.log (d24PUpper B)|

/-- Assemble the three literal D17 factors.

The common physical neighborhood is deliberately
separate from this purely quantitative receipt. -/
theorem d24_prefactor_uniform_budget
    (B : ℝ) (x : TempoJointSpace)
    (hB : 0 < B)
    (hFlo : (1/2 : ℝ) ≤ ‖d17F x‖)
    (hFhi : ‖d17F x‖ ≤ 2)
    (hGlo : 1/(24*B^2) ≤ ‖d17G B x‖)
    (hGhi : ‖d17G B x‖ ≤ 9/(8*B^2))
    (hQlo : 1/(4*B) ≤ ‖d17Q B x‖)
    (hQhi : ‖d17Q B x‖ ≤ 3/(4*B)) :
    0 < d24PLower B ∧
    d24PLower B ≤ ‖d17P B x‖ ∧
    ‖d17P B x‖ ≤ d24PUpper B ∧
    d17P B x ≠ 0 ∧
    |Real.log ‖d17P B x‖| ≤
      d24LogBudget B := by

  let Q := d17Q B x
  let R := tempoPrefactorRoot
    (4*(Real.pi : ℂ)*Q)

  have hQpos : 0 < ‖Q‖ :=
    (show 0 < 1/(4*B) by positivity).trans_le hQlo

  have hQne : Q ≠ 0 :=
    norm_ne_zero_iff.mp hQpos.ne'

  have hpi : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  have hArg :
      4*(Real.pi : ℂ)*Q ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by norm_num) hpi) hQne

  -- Exact square of the selected D15c root.
  have hR2 :
      R^2 = 4*(Real.pi : ℂ)*Q :=
    tempoPrefactorRoot_square hArg

  have hRnorm :
      ‖R‖^2 = 4*Real.pi*‖Q‖ := by
    rw [← Complex.norm_pow,hR2]
    norm_num [norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos]

  have hRlo :
      Real.pi/B ≤ ‖R‖^2 := by

    rw [hRnorm]

    calc
      _ = (4*Real.pi)*(1/(4*B)) := by
        field_simp [hB.ne'] <;> ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hQlo
          (by positivity)

  have hRhi :
      ‖R‖^2 ≤ 3*Real.pi/B := by

    rw [hRnorm]

    calc
      _ ≤ (4*Real.pi)*(3/(4*B)) :=
        mul_le_mul_of_nonneg_left hQhi
          (by positivity)
      _ = _ := by
        field_simp [hB.ne'] <;> ring

  have hslo :
      Real.sqrt (Real.pi/B) ≤ ‖R‖ := by

    have H := Real.sqrt_le_sqrt hRlo
    rwa [Real.sqrt_sq (norm_nonneg R)] at H

  have hshi :
      ‖R‖ ≤ Real.sqrt (3*Real.pi/B) := by

    have H := Real.sqrt_le_sqrt hRhi
    rwa [Real.sqrt_sq (norm_nonneg R)] at H

  have hspos : 0 < Real.sqrt (Real.pi/B) :=
    Real.sqrt_pos.mpr (by positivity)

  have hRpos : 0 < ‖R‖ :=
    hspos.trans_le hslo

  have hnlo :
      (1/2)*(1/(24*B^2)) ≤
        ‖d17F x‖*‖d17G B x‖ :=
    mul_le_mul hFlo hGlo
      (by positivity) (norm_nonneg _)

  have hnhi :
      ‖d17F x‖*‖d17G B x‖ ≤
        2*(9/(8*B^2)) :=
    mul_le_mul hFhi hGhi
      (norm_nonneg _) (by norm_num)

  have hPnorm :
      ‖d17P B x‖ =
        (‖d17F x‖*‖d17G B x‖)/‖R‖ := by
    unfold d17P tempoPrefactorRegular
    rw [norm_div,norm_mul]

  have hlo : d24PLower B ≤ ‖d17P B x‖ := by

    rw [hPnorm]
    unfold d24PLower

    calc
      _ ≤ ((1/2)*(1/(24*B^2)))/‖R‖ :=
        div_le_div_of_nonneg_left
          (by positivity) hRpos hshi
      _ ≤ _ :=
        div_le_div_of_nonneg_right hnlo hRpos.le

  have hhi : ‖d17P B x‖ ≤ d24PUpper B := by

    rw [hPnorm]
    unfold d24PUpper

    calc
      _ ≤ (2*(9/(8*B^2)))/‖R‖ :=
        div_le_div_of_nonneg_right hnhi hRpos.le
      _ ≤ _ :=
        div_le_div_of_nonneg_left
          (by positivity) hspos hslo

  have hcp : 0 < d24PLower B := by
    unfold d24PLower
    positivity

  have hPpos : 0 < ‖d17P B x‖ :=
    hcp.trans_le hlo

  have hloglo := Real.log_le_log hcp hlo
  have hloghi := Real.log_le_log hPpos hhi

  have hlog :
      |Real.log ‖d17P B x‖| ≤ d24LogBudget B := by

    unfold d24LogBudget
    apply abs_le.mpr

    constructor
    · have H :=
        le_max_left
          |Real.log (d24PLower B)|
          |Real.log (d24PUpper B)|

      linarith only [
        H,hloglo,neg_abs_le
          (Real.log (d24PLower B))]

    · exact hloghi.trans
        ((le_abs_self _).trans
          (le_max_right _ _))

  exact ⟨hcp,hlo,hhi,
    norm_ne_zero_iff.mp hPpos.ne',hlog⟩

end
end Nuttall.DeficitII
