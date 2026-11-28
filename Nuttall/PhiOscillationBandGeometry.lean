import Nuttall.PhiOscillationBandCoordinate
import Nuttall.PhiOscillationSeparation
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

namespace Nuttall

open Filter

/-- The logarithmic bands are positive and have strictly separated endpoints
in reverse index order, uniformly throughout the admissible index range. -/
theorem phiOscillation_band_geometry {h a₀ : ℝ}
    (hh : 0 < h) (hh₁ : h < 1) (ha₀ : 0 < a₀) :
    ∀ᶠ k : ℕ in atTop,
      let s (n : ℕ) := Real.log ((k:ℝ)*a₀/(Real.pi*(n:ℝ)^2))
      (∀ n : ℕ, Real.log (k:ℝ) ≤ n → (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) →
        0 < (s n-h/(n:ℝ))/4) ∧
      (∀ n j : ℕ, Real.log (k:ℝ) ≤ n → n < j →
        (s j+h/(j:ℝ))/4 < (s n-h/(n:ℝ))/4) := by
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hlog₁ := tendsto_atTop.1 hlog (max 1 ((1+h)/(1-h)))
  have hlog₂ := tendsto_atTop.1 (Real.tendsto_log_atTop.comp hlog)
    (h+|Real.log (a₀/Real.pi)|+1)
  filter_upwards [hlog₁,hlog₂,eventually_gt_atTop (0:ℕ)] with k hkl hkll hk
  let s (n : ℕ) := Real.log ((k:ℝ)*a₀/(Real.pi*(n:ℝ)^2))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hl : 1 ≤ Real.log (k:ℝ) := (le_max_left _ _).trans hkl
  have hn₁ (n : ℕ) (hn : Real.log (k:ℝ) ≤ n) : 1 ≤ (n:ℝ) := hl.trans hn
  have hs (n : ℕ) (hn : 0 < n) :
      s n = Real.log ((k:ℝ)*a₀/Real.pi)-2*Real.log (n:ℝ) := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold s
    rw [← div_div, Real.log_div (by positivity) (pow_ne_zero _ hn'.ne'),Real.log_pow]
    norm_num
  constructor
  · intro n hn hr
    have hn' := zero_lt_one.trans_le (hn₁ n hn)
    have hb := phiOscillation_band_center_lower hk' hn' ha₀
      (zero_lt_one.trans_le hl) hr
    have hwidth := div_le_self hh.le (hn₁ n hn)
    change 0 < (s n-h/(n:ℝ))/4
    change _ ≤ s n at hb
    change h+|Real.log (a₀/Real.pi)|+1 ≤ Real.log (Real.log (k:ℝ)) at hkll
    linarith only [hb,hwidth,hkll,hh,abs_nonneg (Real.log (a₀/Real.pi)),neg_le_abs (Real.log (a₀/Real.pi))]
  · intro n j hn hnj
    have hn' := zero_lt_one.trans_le (hn₁ n hn)
    have hnat : 0 < n := by exact_mod_cast hn'
    have ht : (1+h)/(1-h) ≤ (n:ℝ) := (le_max_right _ _).trans (hkl.trans hn)
    have hp := (div_le_iff₀ (sub_pos.mpr hh₁)).mp ht
    have hsep : h*(2*(n:ℝ)+1) < 2*(n:ℝ) := by nlinarith only [hp]
    have h := phiOscillationBands_separated (c := Real.log ((k:ℝ)*a₀/Real.pi)) hnat hnj hsep
    change (s j+_)/4 < (s n-_)/4
    rw [hs j (hnat.trans hnj), hs n hnat]
    exact div_lt_div_of_pos_right h (by norm_num)

#print axioms phiOscillation_band_geometry

end Nuttall
