import Nuttall.DeficitIIFiveRankCentralDecay
import Nuttall.DeficitIILiteralMassBudget
import Nuttall.DeficitIIPhaseDerivative20
import Nuttall.DeficitIITuningParameterGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

/-- Uniform saddle-window scale on the actual
physical tuning windows.

No lower logarithmic scale is postulated. -/
theorem eventually_c31_window_scale
    (t₀ U : ℝ)
    (ht₀ : 0 < t₀)
    (hU : 0 ≤ U) :

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ U*e₀^3 →
        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        c13Scale (q:ℝ) ≤ e := by

  let E₀ : ℕ → ℝ :=
    fun q => 1/c28PhysicalW t₀ q

  have hLog :
      Tendsto (fun q : ℕ =>
        Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hElog :
      ∀ᶠ q : ℕ in atTop,
        (1/2:ℝ) ≤
          E₀ q*Real.log (q:ℝ) := by

    filter_upwards [
      hLog.eventually
        (eventually_ge_atTop
          (max 1 (tempoLambertOffset t₀))),
      eventually_ge_atTop (1:ℕ)]
      with q H hq1

    have hq : 0 < q := by omega

    let W := tempoPhysicalW q hq t₀
    let L := Real.log (q:ℝ)

    have hW : 0 < W :=
      tempo_physicalW_pos q hq t₀

    have heq : W+Real.log W =
        L+tempoLambertOffset t₀ :=
      tempo_physicalW_log_eq q hq t₀

    have hL : 1 ≤ L :=
      (le_max_left _ _).trans H

    have hC : tempoLambertOffset t₀ ≤ L :=
      (le_max_right _ _).trans H

    have hWup : W ≤ 2*L := by

      by_cases hw : 1 ≤ W

      · linarith only [
          heq,hC,Real.log_nonneg hw]

      · linarith only [
          hL,lt_of_not_ge hw]

    have hE : E₀ q = 1/W := by
      simp [E₀,c28PhysicalW,hq,W]

    rw [hE]

    change (1/2:ℝ) ≤ (1/W)*L

    calc
      _ ≤ L/W :=
        (le_div_iff₀ hW).mpr
          (by linarith only [hWup])
      _ = _ := by ring

  have hScale :=
    c13_scale_eventually_le
      (atTop : Filter ℕ)
      (fun q : ℕ => (q:ℝ))
      E₀ (1/2) (1/2)
      (by norm_num) (by norm_num)
      tendsto_natCast_atTop_atTop
      hElog

  -- A15 supplies the physical ratio e/e₀.
  -- Its auxiliary common-line constants
  -- are immaterial to this scale estimate.
  filter_upwards [
    hScale,
    eventually_tempo_tuning_parameter_guards
      t₀ U 128 1 (1/2)
      ht₀ hU
      (by norm_num)
      (by norm_num)
      (by norm_num)]
    with q HS HA

  intro hq ec e e₀ hcenter hwin

  obtain ⟨_,_,_,_,_,hlo,_⟩ :=
    HA hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hs₀ :
      c13Scale (q:ℝ) ≤
        (1/2)*e₀ := by

    simpa [E₀,c28PhysicalW,hq,
      e₀,tempoPhysicalEps] using HS

  exact hs₀.trans
    ((le_div_iff₀ he₀).mp hlo)

/-- One-sided control of the actual saddle
normalization.

Uses the exact logarithmic amplitude,
not an arbitrary normalization constant. -/
theorem c31_normalizer_inverse_cap
    (q : ℕ)
    (e A₀ Cₚ : ℝ)
    (Sstar P : ℂ)

    (hq : 0 < q)
    (he : 0 < e)
    (hP : P ≠ 0)

    (hscale3 : 1 ≤ (q:ℝ)*e^3)

    (hAmp :
      -A₀ ≤
        tempoLogAmplitude
          (q:ℝ) e Sstar (Complex.log P))

    (hPlog : Real.log ‖P‖ ≤ Cₚ) :

    (Real.exp ((q:ℝ)*Sstar.re))⁻¹ ≤
      Real.exp (A₀+Cₚ) := by

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hlog :
      0 ≤ Real.log ((q:ℝ)*e^3) :=
    Real.log_nonneg hscale3

  rw [Real.log_mul hqR.ne'
    (pow_ne_zero 3 he.ne'),
    Real.log_pow] at hlog

  norm_num at hlog

  unfold tempoLogAmplitude at hAmp
  rw [Complex.log_re] at hAmp

  have hRe :
      -(A₀+Cₚ) ≤ (q:ℝ)*Sstar.re := by
    linarith only [hAmp,hPlog,hlog]

  rw [← Real.exp_neg]

  exact Real.exp_le_exp.mpr
    (by linarith only [hRe])

/-- C29 mass budget in the common q^(-1/5)
scale, both before and after the exact
saddle normalization.

Rmid is the literal absolute mass.
No other portion of the contour enters. -/
theorem c31_normalized_middle_budget
    (q : ℕ)
    (e k Cmid A₀ Cₚ Rmid : ℝ)
    (Sstar P : ℂ)

    (hq : 0 < q)
    (he : 0 < e)
    (hk : 0 < k)
    (hC : 0 ≤ Cmid)
    (hP : P ≠ 0)

    (hscale3 : 1 ≤ (q:ℝ)*e^3)

    (hse : c13Scale (q:ℝ) ≤ e)

    (hAmp :
      -A₀ ≤
        tempoLogAmplitude
          (q:ℝ) e Sstar (Complex.log P))

    (hPlog : Real.log ‖P‖ ≤ Cₚ)

    (hMass :
      Rmid ≤ Cmid*
        Real.exp (-k*(q:ℝ)*e^4)) :

    Rmid ≤
      Cmid*Real.exp
        (-k/c13Scale (q:ℝ)) ∧

    Rmid /
      Real.exp ((q:ℝ)*Sstar.re) ≤

      (Cmid*Real.exp (A₀+Cₚ))*
        Real.exp
          (-k/c13Scale (q:ℝ)) := by

  let s := c13Scale (q:ℝ)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hscale4 :
      1/s ≤ (q:ℝ)*e^4 := by

    calc
      _ = (q:ℝ)*s^4 :=
        (c15_scale_four hq).symm

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.le hse 4)
          hqR.le

  have hExp :
      Real.exp (-k*(q:ℝ)*e^4) ≤
        Real.exp (-k/s) := by

    apply Real.exp_le_exp.mpr

    have H :=
      mul_le_mul_of_nonneg_left
        hscale4 hk.le

    calc
      _ = -(k*((q:ℝ)*e^4)) := by ring
      _ ≤ -(k*(1/s)) := neg_le_neg H
      _ = _ := by ring

  have hRaw :
      Rmid ≤ Cmid*Real.exp (-k/s) :=
    hMass.trans
      (mul_le_mul_of_nonneg_left hExp hC)

  have hInv :=
    c31_normalizer_inverse_cap
      q e A₀ Cₚ Sstar P
      hq he hP hscale3 hAmp hPlog

  refine ⟨hRaw,?_⟩

  rw [div_eq_mul_inv]

  calc
    _ ≤
      (Cmid*Real.exp (-k/s))*
        Real.exp (A₀+Cₚ) :=
      mul_le_mul hRaw hInv
        (inv_nonneg.mpr (Real.exp_pos _).le)
        (mul_nonneg hC (Real.exp_pos _).le)

    _ =
      (Cmid*Real.exp (A₀+Cₚ))*
        Real.exp (-k/s) := by ring

end
end Nuttall.DeficitII
