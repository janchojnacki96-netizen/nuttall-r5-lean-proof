import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Nuttall.DeficitII

noncomputable section

theorem tempoSaddle_exp_abs_normalized
    {q e Aamp : ℝ} {S P : ℂ}
    (hq : 0 < q)
    (he : 0 < e)
    (hP : P ≠ 0)
    (hamp :
      Aamp =
        q * S.re -
          (1 / 2) * Real.log q -
          (3 / 2) * Real.log e +
          (Complex.log P).re) :
    ‖Complex.exp ((q : ℂ) * S)‖ =
      Real.exp Aamp *
        q ^ (1 / 2 : ℝ) *
        e ^ (3 / 2 : ℝ) / ‖P‖ := by

  have hp : 0 < ‖P‖ :=
    norm_pos_iff.mpr hP

  rw [Complex.log_re] at hamp

  have hh :
      q * S.re =
        Aamp + Real.log q * (1 / 2) +
          Real.log e * (3 / 2) -
            Real.log ‖P‖ := by
    linarith only [hamp]

  rw [Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hh]

  rw [Real.exp_sub, Real.exp_add, Real.exp_add,
    Real.exp_log hp,
    Real.rpow_def_of_pos hq,
    Real.rpow_def_of_pos he]

end

end Nuttall.DeficitII
