import Nuttall.DeficitIIVerticalScalarBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

theorem vertical_phase_budget_absorb_linear
    {a ε y m : ℝ}
    (he : 0 ≤ ε)
    (hemax : ε ≤ 1)
    (hy : 1 ≤ y)
    (ha : 384 * |a| ≤ ε)
    (hm :
      ε/(32*(1+y)) -
        (2+ε)*(|a|/y^2) ≤ m) :
    ε/(64*(1+y)) ≤ m := by

  have hy0 : 0 < y := by linarith
  have hy2 : 0 < y^2 := by positivity
  have hy1 : 0 < 1+y := by positivity

  have hYY : 1+y ≤ 2*y^2 := by
    nlinarith only [
      mul_nonneg (sub_nonneg.mpr hy)
        (show 0 ≤ 2*y+1 by linarith)]

  have hA :
      |a|/y^2 ≤ 2*|a|/(1+y) := by
    apply (div_le_div_iff₀ hy2 hy1).2
    have H :=
      mul_le_mul_of_nonneg_left
        hYY (abs_nonneg a)
    nlinarith only [H]

  have hcost :
      (2+ε)*(|a|/y^2) ≤
        6*|a|/(1+y) := by
    calc
      _ ≤ 3*(|a|/y^2) :=
        mul_le_mul_of_nonneg_right
          (by linarith) (by positivity)
      _ ≤ 3*(2*|a|/(1+y)) :=
        mul_le_mul_of_nonneg_left
          hA (by norm_num)
      _ = _ := by ring

  have hC :
      6*|a|/(1+y) ≤
        ε/(64*(1+y)) := by
    calc
      _ ≤ (ε/64)/(1+y) :=
        div_le_div_of_nonneg_right
          (by linarith only [ha]) hy1.le
      _ = _ := by
        field_simp [hy1.ne'] <;> ring

  have hEq :
      ε/(32*(1+y)) =
        2*(ε/(64*(1+y))) := by
    field_simp [hy1.ne'] <;> ring

  linarith only [hm,hcost,hC,hEq]

end Nuttall.DeficitII
