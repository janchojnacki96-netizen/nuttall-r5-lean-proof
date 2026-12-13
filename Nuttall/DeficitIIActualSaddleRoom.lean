import Nuttall.DeficitIICorrectionGraphHandoff
import Nuttall.DeficitIISaddleRealActionError
import Nuttall.DeficitIISaddleStationaryIdentification
import Nuttall.DeficitIIPhaseDerivative20
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

set_option autoImplicit false

/-- D13 controls the actual displacement
    of the D32 saddle, independently
    of the sign of a. -/
theorem a46_actual_stationary_shift
    {e lam B E : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (he : 0 < e)
    (hB : 0 < B)

    (hsmall : E*e ≤ B^2/2)

    (hIm :
      |(z^2).im+2*B^2*e^3| ≤ E*e^4) :

    let xstar := (c18W S.a S.b z).re

    (3/2)*B^2*e^3 ≤ xstar-S.a ∧

    xstar-S.a ≤ 3*B^2*e^3 := by

  intro xstar

  have hx :
      xstar = S.a-(z^2).im := by

    simp [xstar,c18W,Complex.add_re,
      cartPoint_re,Complex.I_mul_re,
      sub_eq_add_neg]

  have hErr :
      E*e^4 ≤ (B^2/2)*e^3 := by

    calc
      E*e^4 = (E*e)*e^3 := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hsmall (pow_nonneg he.le 3)

  have hpos : 0 ≤ B^2*e^3 := by
    positivity

  rw [hx]

  constructor <;>
    nlinarith only [
      (abs_le.mp hIm).1,
      (abs_le.mp hIm).2,
      hErr,hpos]

/-- Recover positive absolute room from
    the literal D20 action and D13 shift.

    z is the actual D32 stationary root.
    f is precisely the A44 cut.

    No second scalar saddle is selected. -/
theorem a46_same_saddle_room_of_action
    {e lam B E F δ m X J d U : ℝ}

    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (z : ℂ)

    (Hcut :
      A44PhysicalCutData
        S f δ m X J d U)

    (he : 0 < e)
    (hB : 0 < B)

    (hImSmall : E*e ≤ B^2/2)
    (hActSmall : F*e ≤ B^3/6)

    (hIm :
      |(z^2).im+2*B^2*e^3| ≤ E*e^4) :

    let w := c18W S.a S.b z

    let Astar :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e f w -
        ((B*e:ℝ):ℂ)*w

    let xstar := w.re

    -- Exact D20 real-action receipt.

    |Astar.re+
      B*e*(S.a+(2/3)*B^2*e^3)| ≤
        F*e^5 →

    -- Missing one-sided tuning receipt.

    Astar.re ≤ (B^3/6)*e^4 →

    C28GraphData S f J m ∧

    C28SaddleRoom
      S xstar (B^2/2) (3*B^2) := by

  intro w Astar xstar hAction hUpper

  have hErr :
      F*e^5 ≤ (B^3/6)*e^4 := by

    calc
      F*e^5 = (F*e)*e^4 := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hActSmall (pow_nonneg he.le 4)

  -- D20 excludes a signed endpoint
  -- that is too far to the left.

  have ha :
      -(B^2*e^3) ≤ S.a := by

    apply (mul_le_mul_iff_right₀
      (mul_pos hB he)).mp

    nlinarith only [
      (abs_le.mp hAction).1,
      hUpper,hErr]

  -- Actual D13 displacement.

  obtain ⟨hShiftLo,hShiftHi⟩ :=
    a46_actual_stationary_shift
      S z he hB hImSmall hIm

  have hLo :
      (B^2/2)*e^3 ≤ xstar := by

    change
      (B^2/2)*e^3 ≤
        (c18W S.a S.b z).re

    nlinarith only [hShiftLo,ha]

  exact ⟨
    a45_c28_graph_data Hcut,
    ⟨hLo,hShiftHi⟩⟩

/-- The exact logarithmic amplitude
    normalization converts a bounded
    physical amplitude into the remaining
    one-sided real-action receipt.

    Hmax and L0 are fixed scalar budgets.
    No positivity of xstar is assumed. -/
theorem a46_action_upper_of_log_amplitude
    {q e B Hmax L0 : ℝ}
    {Astar Lstar : ℂ}

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)

    (hAmp :
      tempoLogAmplitude
        q e Astar Lstar ≤ Hmax)

    (hPref : -Lstar.re ≤ L0)

    (hScale :
      Hmax+Real.log q/2+L0 ≤
        q*((B^3/6)*e^4)) :

    Astar.re ≤ (B^3/6)*e^4 := by

  have hLog :
      Real.log e ≤ 0 :=
    Real.log_nonpos he.le he1

  unfold tempoLogAmplitude at hAmp

  apply (mul_le_mul_iff_right₀ hq).mp

  linarith only [
    hAmp,hPref,hScale,hLog]

end
end Nuttall.DeficitII
