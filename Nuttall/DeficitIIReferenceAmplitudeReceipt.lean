import Nuttall.DeficitIIPhysicalAmplitudeSafeSlab
import Nuttall.DeficitIICentralPhysicalSigns
import Nuttall.DeficitIICentralAmplitudeZero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

set_option autoImplicit false

/-- Transfer the D18/D36 amplitude value
    to the supplied actual stationary point.

    Equality of real actions and prefactor
    norms is sufficient.

    No equality of logarithmic branches
    or complete complex phases is needed. -/
theorem a53_reference_value_of_d18
    {q er lam B Href : ℝ}

    (Sr : TempoA16Saddle er lam)
    (fr : ℝ → ℝ)
    (zr : ℂ)

    (A P : ℝ → ℂ)

    (hAction :
      (A er).re =
        (d34Action B Sr fr zr).re)

    (hPref :
      ‖P er‖ =
        ‖d34Prefactor B Sr zr‖)

    (hValue :
      |d18Amplitude q A P er| ≤ Href) :

    |tempoLogAmplitude
      q er
      (d34Action B Sr fr zr)
      (Complex.log
        (d34Prefactor B Sr zr))| ≤ Href := by

  unfold d18Amplitude tempoLogAmplitude at hValue

  unfold tempoLogAmplitude

  rw [Complex.log_re,← hAction,← hPref]

  simpa only [Complex.log_re] using hValue

/-- The actual D18 center fits the A44
    physical tuning budget.

    This does NOT establish existence
    of the center. -/
theorem a53_d18_center_budget
    {B e₀ er M : ℝ}

    (he₀ : 0 ≤ e₀)
    (hM : 2*B^2 ≤ M)

    (hCenter :
      er ∈ Icc (d18Left B e₀) e₀) :

    |er-e₀| ≤ M*e₀^3 := by

  have hleft := hCenter.1

  unfold d18Left at hleft

  have H :=
    mul_le_mul_of_nonneg_right
      hM (pow_nonneg he₀ 3)

  rw [abs_of_nonpos
    (sub_nonpos.mpr hCenter.2)]

  nlinarith only [hleft,H]

/-- A single actual bounded-amplitude
    reference gives BOTH required receipts:

    A47/A48 geometric margin,
    A52 lower amplitude bound.

    Use A47b on the very same witness
    twice, not on a newly chosen pair. -/
theorem a53_reference_margin_of_value
    {q er lam B E Href : ℝ}

    (Sr : TempoA16Saddle er lam)
    (fr : ℝ → ℝ)
    (zr : ℂ)

    (hq : 0 < q)
    (he : 0 < er)
    (hB : 0 < B)
    (hHref : 0 ≤ Href)

    (hSmall : E*er ≤ B^3/48)

    -- Actual D33 action error.
    (hAction :
      |(d34Action B Sr fr zr).re+
        B*er*(Sr.a+(2/3)*B^2*er^3)| ≤
          E*er^5)

    -- Actual A47a normalization cost.
    (hCost :
      |a47LogCost q er
        (d34Prefactor B Sr zr)|+Href ≤
          (B^3/48)*q*er^4)

    (hValue :
      |tempoLogAmplitude
        q er
        (d34Action B Sr fr zr)
        (Complex.log
          (d34Prefactor B Sr zr))| ≤ Href) :

    -(17/24)*B^2*er^3 ≤ Sr.a ∧

    -Href ≤ tempoLogAmplitude
      q er
      (d34Action B Sr fr zr)
      (Complex.log
        (d34Prefactor B Sr zr)) := by

  have hBounds :=
    abs_le.mp hValue

  have hSafe :=
    a47_same_pair_safe_slab
      (B:=B) (E:=E) (Hmax:=Href)
      Sr Sr fr fr zr zr
      hq he hB hHref
      le_rfl hSmall
      hAction hAction
      hCost hCost

  exact ⟨hSafe.1 hBounds.2,
    hBounds.1⟩

end
end Nuttall.DeficitII




