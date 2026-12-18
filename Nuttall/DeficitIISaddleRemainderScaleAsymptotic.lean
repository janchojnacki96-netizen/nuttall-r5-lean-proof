import Nuttall.DeficitIISaddleAmplitudeErrorScale
import Nuttall.DeficitIISaddleWindowRemainderScale

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

/-- The physical saddle scale divided by the squared central epsilon
still vanishes uniformly for every epsilon at least half the central one. -/
theorem eventually_d85_physical_saddle_scale_small
    (t₀ : ℝ)
    {η : ℝ} (hη : 0 < η) :

    ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,

        let e₀ := tempoPhysicalEps q hq t₀
        ∀ e : ℝ, e₀/2 ≤ e →
          c13Scale (q:ℝ) / (e^3*e₀^2) < η := by

  have hLog :
      Tendsto (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hDecay :
      Tendsto
        (fun q : ℕ =>
          Real.log (q:ℝ)^5/
            (q:ℝ)^(1/5:ℝ))
        atTop (𝓝 0) :=
    (tempoSaddle_log_window_vanish
      5 (alpha:=1/5) (by norm_num)).comp
        tendsto_natCast_atTop_atTop

  have h8 :
      Tendsto
        (fun q : ℕ =>
          256*(Real.log (q:ℝ)^5/
            (q:ℝ)^(1/5:ℝ)))
        atTop (𝓝 0) := by

    simpa only [mul_zero] using
      (tendsto_const_nhds
        (x:=(256:ℝ))).mul hDecay

  filter_upwards [
    hLog.eventually
      (eventually_ge_atTop
        (max 1 (tempoLambertOffset t₀))),
    (tendsto_order.1 h8).2 η hη]
    with q hLarge hSmall

  intro hq e₀ e he

  let W := tempoPhysicalW q hq t₀
  let L := Real.log (q:ℝ)

  have hw : 0 < W :=
    tempo_physicalW_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hEq := tempo_physicalW_log_eq q hq t₀

  change W+Real.log W =
    L+tempoLambertOffset t₀ at hEq

  have hL : 1 ≤ L :=
    (le_max_left _ _).trans hLarge

  have hOffset : tempoLambertOffset t₀ ≤ L :=
    (le_max_right _ _).trans hLarge

  have hWup : W ≤ 2*L := by
    by_cases h : 1 ≤ W
    · linarith only [
        hEq,hOffset,Real.log_nonneg h]
    · linarith only [hL,lt_of_not_ge h]

  have hp :
      0 < (q:ℝ)^(1/5:ℝ) :=
    Real.rpow_pos_of_pos hqR _

  have he₀ : 0<e₀ := by
    change 0<1/W
    positivity
  have hepos : 0<e := (half_pos he₀).trans_le he
  have hDen : (e₀/2)^3 * e₀^2 ≤ e^3 * e₀^2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3) (by positivity)
  have hc : 0 ≤ c13Scale (q:ℝ) := by
    unfold c13Scale
    positivity
  calc
    _ ≤ c13Scale (q:ℝ)/((e₀/2)^3*e₀^2) :=
      div_le_div_of_nonneg_left hc (by positivity) hDen
    _ = 8*W^5/(q:ℝ)^(1/5:ℝ) := by
      change c13Scale (q:ℝ)/(((1/W)/2)^3*(1/W)^2) = _
      rw [c13Scale, Real.rpow_neg hqR.le]
      field_simp [hw.ne',hp.ne'] <;> ring
    _ ≤ 8*(2*L)^5/(q:ℝ)^(1/5:ℝ) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hWup 5) (by norm_num)) hp.le
    _ = 256*(L^5/(q:ℝ)^(1/5:ℝ)) := by ring
    _ < η := hSmall

end
end Nuttall.DeficitII
