module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

namespace Nuttall.DeficitI

open MeasureTheory Set

theorem hilbertSinc_origin_bound
    {ε : ℝ} (hε : 0 ≤ ε) :
    |∫ x in (0 : ℝ)..ε, Real.sinc x| ≤ ε := by
  have h :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := Real.sinc)
      (a := 0) (b := ε) (C := 1) (by
        intro x hx
        rw [Real.norm_eq_abs]
        exact Real.abs_sinc_le_one x)
  simpa only [Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hε, one_mul] using h

end Nuttall.DeficitI

