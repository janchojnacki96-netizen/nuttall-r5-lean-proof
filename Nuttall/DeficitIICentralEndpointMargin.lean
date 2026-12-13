import Nuttall.DeficitIIFiveRankGeometry
import Nuttall.DeficitIICentralAmplitudeScale
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open scoped Topology

noncomputable section

/-- Sharp right endpoint margin for every real
lambda in the physical five-rank neighborhood.

The scalar saddle is exactly the A16 saddle.
No tuned amplitude or action sign is assumed. -/
theorem eventually_d27_right_endpoint_margin
    (t₀ B : ℝ)
    (hB : 0 < B) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      ∀ S : TempoA16Saddle e₀ lam,
        |S.a| ≤ (B^2/6)*e₀^3 := by

  have hLog :
      Tendsto (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hδ : 0 < B^2/270 := by positivity

  filter_upwards [
    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(4*tempoA16L) by positivity),
    eventually_tempo_amplitude_scale t₀ 0 hδ,
    hLog.eventually (eventually_ge_atTop (1:ℝ))]
    with q Hsmall Hscale Hlog

  intro hq lam e₀ hnear S

  obtain ⟨he,he1,_,hbudget⟩ := Hscale hq

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have heL : e₀*tempoA16L ≤ 1/4 := by

    have H := (lt_div_iff₀
      (show 0 < 4*tempoA16L by positivity)).mp
        (Hsmall hq)

    nlinarith only [H]

  have hspec :=
    tempoA16_central_spec he.le heL

  -- D19a's quartic amplitude buffer implies
  -- an arbitrarily strong cubic mesh buffer.

  have hnum :
      (2:ℝ) ≤ |2*Real.log (q:ℝ)+0| := by
    linarith only [
      Hlog,le_abs_self (2*Real.log (q:ℝ)+0)]

  have hscale :
      (2:ℝ) ≤ (B^2/270)*(q:ℝ)*e₀^4 :=
    hnum.trans hbudget.le

  have hpower : e₀^4 ≤ e₀^3 := by
    calc
      _ = e₀^3*e₀ := by ring
      _ ≤ e₀^3*1 :=
        mul_le_mul_of_nonneg_left he1
          (pow_nonneg he.le 3)
      _ = _ := mul_one _

  have hscale' :=
    mul_le_mul_of_nonneg_left hpower
      (show 0 ≤ (B^2/270)*(q:ℝ)
        by positivity)

  have hmesh :
      90/(q:ℝ) ≤ (B^2/6)*e₀^3 := by

    apply (div_le_iff₀ hqR).mpr
    nlinarith only [hscale,hscale']

  -- Exact A16 scalar comparison at the right
  -- endpoint, not the coarse whole-window bound.

  calc
    |S.a| ≤
        9*|lam-(1+e₀*tempoA16CentralU e₀)| :=
      tempoA16_saddle_central_bound
        he S hspec.1 hspec.2

    _ ≤ 9*(10/(q:ℝ)) :=
      mul_le_mul_of_nonneg_left hnear
        (by norm_num)

    _ = 90/(q:ℝ) := by ring

    _ ≤ (B^2/6)*e₀^3 := hmesh

end
end Nuttall.DeficitII
