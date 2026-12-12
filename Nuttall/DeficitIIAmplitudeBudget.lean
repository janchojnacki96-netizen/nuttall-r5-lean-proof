import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

open Filter Asymptotics
open scoped Topology

/-- Choose a fixed relative amplitude margin. -/
theorem phaseAmplitude_exists_kappa
    {d b : ℝ}
    (hd : 0 ≤ d)
    (hdb : d < b) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ d < κ * b := by
  have hb : 0 < b := hd.trans_lt hdb
  have hdr : d / b < 1 :=
    (div_lt_iff₀ hb).2 (by simpa using hdb)
  obtain ⟨κ, hκd, hκ1⟩ := exists_between hdr
  exact ⟨κ,
    (div_nonneg hd hb.le).trans_lt hκd,
    hκ1,
    (div_lt_iff₀ hb).mp hκd⟩

/-- The derivative of exp at zero gives a local
Lipschitz bound with any constant strictly above one. -/
theorem phaseAmplitude_exp_near_zero
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℝ in 𝓝 0,
      |Real.exp h - 1| ≤ (1 + η) * |h| := by
  have hD : HasDerivAt Real.exp 1 (0 : ℝ) := by
    simpa only [Real.exp_zero] using
      Real.hasDerivAt_exp 0

  have hsmall :
      (fun h : ℝ => Real.exp h - 1 - h)
        =o[𝓝 0] (fun h : ℝ => h) := by
    simpa only [Real.exp_zero, sub_zero,
      smul_eq_mul, mul_one] using hD.isLittleO

  filter_upwards [hsmall.def hη] with h hh

  have hbound :
      |Real.exp h - 1 - h| ≤ η * |h| := by
    simpa only [Real.norm_eq_abs] using hh

  have heq :
      Real.exp h - 1 =
        (Real.exp h - 1 - h) + h := by ring

  calc
    |Real.exp h - 1| =
        |(Real.exp h - 1 - h) + h| :=
      congrArg abs heq
    _ ≤ |Real.exp h - 1 - h| + |h| :=
      abs_add_le _ _
    _ ≤ η * |h| + |h| :=
      add_le_add_right hbound _
    _ = (1 + η) * |h| := by ring

/-- The assumed amplitude envelope implies H → 0. -/
private theorem phaseAmplitude_tendsto_zero
    {ι : Type*} {l : Filter ι}
    {eps H : ι → ℝ} {d : ℝ}
    (heps : Tendsto eps l (𝓝 0))
    (hH : ∀ᶠ i in l, |H i| ≤ d * eps i) :
    Tendsto H l (𝓝 0) := by
  have hdlim :
      Tendsto (fun _ : ι => d) l (𝓝 d) :=
    tendsto_const_nhds
  have hlim :
      Tendsto (fun i => d * eps i) l (𝓝 0) := by
    simpa only [mul_zero] using hdlim.mul heps
  apply squeeze_zero_norm' _ hlim
  simpa only [Real.norm_eq_abs] using hH

/-- Exact conversion of the amplitude error into
the exponential error at the reflected logarithm. -/
theorem phaseAmplitude_relative_identity (H : ℝ) :
    |1 - Real.exp H| =
      |Real.exp (-H) - 1| * Real.exp H := by
  have heq :
      1 - Real.exp H =
        (Real.exp (-H) - 1) * Real.exp H := by
    rw [sub_mul, one_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero]
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos H)]

/-- Eventually, the physical amplitude A = exp H
satisfies the relative closeness required by D6.

The fixed κ is chosen with d < κ*b and κ < 1.
No quotient expansion is assumed. -/
theorem phaseAmplitude_relative_eventually
    {ι : Type*} {l : Filter ι}
    (eps H β : ι → ℝ)
    (d b κ : ℝ)
    (hd : 0 ≤ d)
    (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1)
    (hgap : d < κ * b)
    (heps : Tendsto eps l (𝓝 0))
    (hepspos : ∀ᶠ i in l, 0 < eps i)
    (hH : ∀ᶠ i in l, |H i| ≤ d * eps i)
    (hβ : ∀ᶠ i in l, b * eps i ≤ β i) :
    ∀ᶠ i in l,
      |1 - Real.exp (H i)| ≤
        κ * β i * Real.exp (H i) := by

  -- Choose a positive, fixed derivative slack.
  let η : ℝ := (κ * b - d) / (d + 1)

  have hden : 0 < d + 1 := by linarith

  have hη : 0 < η :=
    div_pos (sub_pos.mpr hgap) hden

  have hηeq : η * (d + 1) = κ * b - d :=
    div_mul_cancel₀ _ (ne_of_gt hden)

  have hslack : (1 + η) * d ≤ κ * b := by
    nlinarith only [hηeq, hη.le]

  have hHlim : Tendsto H l (𝓝 0) :=
    phaseAmplitude_tendsto_zero heps hH

  have hneg :
      Tendsto (fun i => -H i) l (𝓝 0) := by
    simpa only [neg_zero] using hHlim.neg

  have hexp : ∀ᶠ i in l,
      |Real.exp (-H i) - 1| ≤
        (1 + η) * |H i| := by
    simpa only [abs_neg] using
      hneg.eventually
        (phaseAmplitude_exp_near_zero hη)

  filter_upwards [hexp, hepspos, hH, hβ]
    with i hi hεi hHi hβi

  have hrel :
      |Real.exp (-H i) - 1| ≤ κ * β i := by
    calc
      _ ≤ (1 + η) * |H i| := hi
      _ ≤ (1 + η) * (d * eps i) :=
        mul_le_mul_of_nonneg_left hHi
          (by linarith)
      _ = ((1 + η) * d) * eps i := by ring
      _ ≤ (κ * b) * eps i :=
        mul_le_mul_of_nonneg_right hslack hεi.le
      _ = κ * (b * eps i) := by ring
      _ ≤ κ * β i :=
        mul_le_mul_of_nonneg_left hβi hκ0

  rw [phaseAmplitude_relative_identity]
  exact mul_le_mul_of_nonneg_right hrel
    (Real.exp_pos _).le

/-- Little-o of eps² is eventually strictly smaller
than the relative negative-sign budget of D6.

The proof reserves half of a fixed positive
lower bound on that budget. -/
theorem phaseAmplitude_remainder_eventually
    {ι : Type*} {l : Filter ι}
    (eps H β R : ι → ℝ)
    (d b κ : ℝ)
    (hb : 0 < b)
    (hκ0 : 0 ≤ κ)
    (hκ1 : κ < 1)
    (heps : Tendsto eps l (𝓝 0))
    (hepspos : ∀ᶠ i in l, 0 < eps i)
    (hH : ∀ᶠ i in l, |H i| ≤ d * eps i)
    (hβ : ∀ᶠ i in l, b * eps i ≤ β i)
    (hR : R =o[l] (fun i => eps i ^ 2)) :
    ∀ᶠ i in l,
      |R i| <
        (1 - κ ^ 2) * β i ^ 2 *
          Real.exp (H i) ^ 2 := by

  have hκsq : 0 < 1 - κ ^ 2 := by
    have hh : 0 < (1 - κ) * (1 + κ) :=
      mul_pos (sub_pos.mpr hκ1) (by linarith)
    nlinarith only [hh]

  let c : ℝ := (1 - κ ^ 2) * b ^ 2 / 4

  have hc : 0 < c :=
    div_pos (mul_pos hκsq (pow_pos hb 2))
      (by norm_num)

  have hHlim : Tendsto H l (𝓝 0) :=
    phaseAmplitude_tendsto_zero heps hH

  have hAlim :
      Tendsto (fun i => Real.exp (H i)) l (𝓝 1) :=
    Real.tendsto_exp_nhds_zero_nhds_one.comp hHlim

  have hA : ∀ᶠ i in l,
      (1 / 2 : ℝ) < Real.exp (H i) :=
    Filter.Tendsto.eventually_const_lt
      (by norm_num : (1 / 2 : ℝ) < 1) hAlim

  have hc2 : 0 < c / 2 := by linarith

  have hRbound := hR.def hc2

  filter_upwards [hRbound, hA, hepspos, hβ]
    with i hi hAi hεi hβi

  have hRi : |R i| ≤ c / 2 * eps i ^ 2 := by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (eps i))] using hi

  have hβsq :
      (b * eps i) ^ 2 ≤ β i ^ 2 :=
    pow_le_pow_left₀
      (mul_nonneg hb.le hεi.le) hβi 2

  have hAsq :
      (1 / 2 : ℝ) ^ 2 ≤ Real.exp (H i) ^ 2 :=
    pow_le_pow_left₀
      (by norm_num : 0 ≤ (1 / 2 : ℝ))
      hAi.le 2

  have hbudget :
      c * eps i ^ 2 ≤
        (1 - κ ^ 2) * β i ^ 2 *
          Real.exp (H i) ^ 2 := by
    calc
      c * eps i ^ 2 =
          (1 - κ ^ 2) * (b * eps i) ^ 2 *
            (1 / 2 : ℝ) ^ 2 := by
        dsimp only [c]
        ring
      _ ≤ (1 - κ ^ 2) * β i ^ 2 *
            Real.exp (H i) ^ 2 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hβsq hκsq.le)
          hAsq
          (sq_nonneg (1 / 2 : ℝ))
          (mul_nonneg hκsq.le (sq_nonneg (β i)))

  have hhalf : c / 2 < c := by linarith

  exact
    (hRi.trans_lt
      (mul_lt_mul_of_pos_right hhalf
        (pow_pos hεi 2))).trans_le hbudget

end Nuttall.DeficitII
