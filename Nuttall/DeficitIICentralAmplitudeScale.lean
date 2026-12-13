import Nuttall.DeficitIIPhysicalTime
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Filter Set
open scoped Topology

noncomputable section

/-- Exact physical Lambert scale:

(2 log q + C) / (q * epsilon0^4) tends to zero.

The dependent positivity proof hq avoids an
artificial extension of the physical epsilon at q=0. -/
theorem eventually_tempo_amplitude_ratio_small
    (t₀ C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      |(2*Real.log (q : ℝ)+C) /
        ((q : ℝ)*(tempoPhysicalEps q hq t₀)^4)|
          < η := by

  have hLog :
      Tendsto (fun q : ℕ => Real.log (q : ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have h5 :
      Tendsto
        (fun q : ℕ => Real.log (q : ℝ)^5/(q : ℝ))
        atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 5)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop

  have hscaled :
      Tendsto
        (fun q : ℕ =>
          16*(2+ |C|) *
            (Real.log (q : ℝ)^5/(q : ℝ)))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto
        (fun _ : ℕ => (16*(2+ |C|) : ℝ))
        atTop (𝓝 (16*(2+ |C|))) from
          tendsto_const_nhds).mul h5

  filter_upwards [
    hLog.eventually
      (eventually_ge_atTop
        (max 1 (tempoLambertOffset t₀))),
    (tendsto_order.1 hscaled).2 η hη]
    with q H hsmall

  intro hq

  let W := tempoPhysicalW q hq t₀
  let L := Real.log (q : ℝ)

  have hw : 0 < W :=
    tempo_physicalW_pos q hq t₀

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have he := tempo_physicalW_log_eq q hq t₀

  change W+Real.log W =
    L+tempoLambertOffset t₀ at he

  have hL : 1 ≤ L :=
    (le_max_left _ _).trans H

  have hL0 : 0 ≤ L := by linarith

  have hC : tempoLambertOffset t₀ ≤ L :=
    (le_max_right _ _).trans H

  -- Same Lambert upper bound as the cubic mesh.
  have hWup : W ≤ 2*L := by
    by_cases h : 1 ≤ W
    · linarith only [he,hC,Real.log_nonneg h]
    · linarith only [hL,lt_of_not_ge h]

  have hW4 :=
    pow_le_pow_left₀ hw.le hWup 4

  have hnum :
      |2*L+C| ≤ (2+ |C|)*L := by
    calc
      _ ≤ |2*L|+ |C| := abs_add_le _ _
      _ = 2*L+ |C| := by
        rw [abs_of_nonneg
          (mul_nonneg (by norm_num) hL0)]
      _ ≤ _ := by
        nlinarith only
          [mul_nonneg (abs_nonneg C)
            (sub_nonneg.mpr hL)]

  have hprod :
      |2*L+C| * W^4 ≤
        ((2+ |C|)*L)*(2*L)^4 :=
    mul_le_mul hnum hW4
      (pow_nonneg hw.le 4)
      (by positivity)

  have hid :
      (2*L+C)/((q : ℝ)*(1/W)^4) =
        (2*L+C)*W^4/(q : ℝ) := by
    field_simp [hw.ne',hqR.ne'] <;> ring

  change
    |(2*L+C)/((q : ℝ)*(1/W)^4)| < η

  rw [hid,abs_div,abs_of_pos hqR,
    abs_mul,abs_of_nonneg (pow_nonneg hw.le 4)]

  calc
    _ ≤ ((2+ |C|)*L)*(2*L)^4/(q : ℝ) :=
      div_le_div_of_nonneg_right hprod hqR.le
    _ = 16*(2+ |C|)*(L^5/(q : ℝ)) := by ring
    _ < η := hsmall

/-- Direct receipt for D18.

Combines the existing cubic mesh with the
fourth-power amplitude normalization budget. -/
theorem eventually_tempo_amplitude_scale
    (t₀ C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      let e₀ := tempoPhysicalEps q hq t₀
      0 < e₀ ∧ e₀ ≤ 1 ∧
      1/(q : ℝ) ≤ e₀/2 ∧
      |2*Real.log (q : ℝ)+C| <
        δ*(q : ℝ)*e₀^4 := by

  filter_upwards [
    eventually_tempo_physicalEps_small t₀
      (show (0 : ℝ) < 1 by norm_num),
    eventually_tempo_mesh_le_cubic t₀,
    eventually_tempo_amplitude_ratio_small
      t₀ C hδ]
    with q hs hm hratio

  intro hq

  let e := tempoPhysicalEps q hq t₀

  have he : 0 < e :=
    tempo_physicalEps_pos q hq t₀

  have he1 : e ≤ 1 := (hs hq).le

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have he2 : e^2 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 2

  have he3 : e^3 ≤ e := by
    calc
      e^3 = e*e^2 := by ring
      _ ≤ e*1 :=
        mul_le_mul_of_nonneg_left he2 he.le
      _ = e := mul_one _

  have hmesh :
      10*(1/(q : ℝ)) ≤ e := by
    calc
      _ = 10/(q : ℝ) := by ring
      _ ≤ e^3 := hm hq
      _ ≤ e := he3

  have hhalf : 1/(q : ℝ) ≤ e/2 := by
    linarith only [hmesh,one_div_pos.mpr hqR]

  have hden : 0 < (q : ℝ)*e^4 :=
    mul_pos hqR (pow_pos he 4)

  have H := hratio hq

  change
    |(2*Real.log (q : ℝ)+C) /
      ((q : ℝ)*e^4)| < δ at H

  rw [abs_div,abs_of_pos hden] at H

  refine ⟨he,he1,hhalf,?_⟩

  calc
    _ < δ*((q : ℝ)*e^4) :=
      (div_lt_iff₀ hden).mp H
    _ = δ*(q : ℝ)*e^4 := by ring

end
end Nuttall.DeficitII
