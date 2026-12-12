import Nuttall.DeficitIISaddleLocalBranch
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Filter
open scoped Topology

/-- Exact physical second derivative on the
chosen square-root lift, away from its tip. -/
theorem tempoSaddle_second_derivative
    (H S' : ℂ → ℂ)
    (A z w S2 : ℂ)
    (hz : z ≠ 0)
    (hH : AnalyticAt ℂ H (z ^ 2))
    (hS2 : HasDerivAt S' S2
      (A + I * z ^ 2))
    (hEq : ∀ᶠ v in 𝓝 z,
      S' (A + I * v ^ 2) =
        tempoSaddleMap H v - w) :
    S2 =
      (H (z ^ 2) +
        2 * z ^ 2 * deriv H (z ^ 2)) /
          (2 * I * z) := by

  have hdW :
      HasDerivAt
        (fun v : ℂ => A + I * v ^ 2)
        (2 * I * z) z := by

    convert
      (((hasDerivAt_pow 2 z).const_mul I)
        .const_add A) using 1 <;> ring

  have hd1 := hS2.comp z hdW

  have hd2 :=
    (tempoSaddleMap_hasDerivAt hH).sub_const w

  have hd2' :=
    hd2.congr_of_eventuallyEq hEq

  have heq :
      S2 * (2 * I * z) =
        tempoSaddleMapDeriv H z :=
    hd1.unique hd2'

  have hn : 2 * I * z ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (by norm_num) I_ne_zero)
      hz

  apply (eq_div_iff hn).mpr

  rw [heq]

  unfold tempoSaddleMapDeriv
  ring

end Nuttall.DeficitII
