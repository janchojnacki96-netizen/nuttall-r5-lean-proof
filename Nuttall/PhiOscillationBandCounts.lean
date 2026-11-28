import Nuttall.PhiOscillationHarmonicBands

namespace Nuttall

open Filter

/-- Integer rounding of each phase span costs at most two samples per
band. These losses are negligible relative to k log k. -/
theorem phiOscillation_band_counts {α a : ℝ} (hα : 0 < α) (ha : a < α/2) :
    ∀ᶠ k : ℕ in atTop,
      let bands := Finset.Icc ⌈Real.log (k:ℝ)⌉₊ ⌊Real.sqrt (k:ℝ)/Real.log (k:ℝ)⌋₊
      (∀ n ∈ bands, 1 ≤ α*(k:ℝ)/(n:ℝ)) ∧
      a*(k:ℝ)*Real.log (k:ℝ) ≤
        ∑ n ∈ bands, ((⌊α*(k:ℝ)/(n:ℝ)⌋₊-1:ℕ):ℝ) := by
  let ε := (α/2-a)/(2*α)
  have hε : 0 < ε := by unfold ε; positivity
  let d := α*(1/2-ε)-a
  have hd : 0 < d := by
    have he : α*ε = (α/2-a)/2 := by dsimp [ε]; field_simp
    unfold d
    nlinarith only [he,ha]
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsum := hcast.eventually (phiOscillation_harmonic_bands_eventually hε)
  have hlog := tendsto_atTop.1 (Real.tendsto_log_atTop.comp hcast) (max (max 1 (1/α)) (2/d))
  filter_upwards [hsum,hlog,eventually_ge_atTop (1:ℕ)] with k hkSum hklog hk
  let bands := Finset.Icc ⌈Real.log (k:ℝ)⌉₊ ⌊Real.sqrt (k:ℝ)/Real.log (k:ℝ)⌋₊
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := zero_lt_one.trans_le hk₁
  have hl₁ : 1 ≤ Real.log (k:ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hklog)
  have hl₀ : 0 < Real.log (k:ℝ) := zero_lt_one.trans_le hl₁
  have hlogα : 1/α ≤ Real.log (k:ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hklog)
  have hlogd : 2/d ≤ Real.log (k:ℝ) := (le_max_right _ _).trans hklog
  have hsqrt : Real.sqrt (k:ℝ) ≤ (k:ℝ) :=
    (Real.sqrt_le_left hk₀.le).mpr (by nlinarith [mul_nonneg hk₀.le (sub_nonneg.mpr hk₁)])
  have hlo (n : ℕ) (hn : n ∈ bands) : Real.log (k:ℝ) ≤ (n:ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
  have hhi (n : ℕ) (hn : n ∈ bands) : (n:ℝ) ≤ Real.sqrt (k:ℝ)/Real.log (k:ℝ) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n:ℝ) ≤ (⌊Real.sqrt (k:ℝ)/Real.log (k:ℝ)⌋₊:ℝ)).trans
      (Nat.floor_le (by positivity))
  have hcounts (n : ℕ) (hn : n ∈ bands) : 1 ≤ α*(k:ℝ)/(n:ℝ) := by
    have hn0 := hl₀.trans_le (hlo n hn)
    apply (le_div_iff₀ hn0).mpr
    have hal : 1 ≤ α*Real.log (k:ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hα).mp hlogα
    have hnk := (le_div_iff₀ hl₀).mp (hhi n hn)
    have hm := mul_le_mul_of_nonneg_left hal hn0.le
    linarith only [hnk, mul_le_mul_of_nonneg_left hnk hα.le,
      mul_le_mul_of_nonneg_left hsqrt hα.le,
      show (n:ℝ) ≤ α*((n:ℝ)*Real.log (k:ℝ)) by linarith only [hm]]
  refine ⟨hcounts,?_⟩
  have hcard : (bands.card:ℝ) ≤ (k:ℝ) := by
    let U := ⌊Real.sqrt (k:ℝ)/Real.log (k:ℝ)⌋₊
    have hleft : 1 ≤ ⌈Real.log (k:ℝ)⌉₊ := by
      exact_mod_cast (hl₁.trans (Nat.le_ceil (Real.log (k:ℝ))))
    have hcard : bands.card ≤ U := by
      unfold bands U
      rw [Nat.card_Icc]
      omega
    exact (by exact_mod_cast hcard : (bands.card:ℝ) ≤ (U:ℝ)).trans
      ((Nat.floor_le (by positivity)).trans ((div_le_self (Real.sqrt_nonneg _) hl₁).trans hsqrt))
  have hround (n : ℕ) (hn : n ∈ bands) :
      α*(k:ℝ)/(n:ℝ)-2 ≤ ((⌊α*(k:ℝ)/(n:ℝ)⌋₊-1:ℕ):ℝ) := by
    have hf : 1 ≤ ⌊α*(k:ℝ)/(n:ℝ)⌋₊ := by
      exact (Nat.one_le_floor_iff _).mpr (hcounts n hn)
    rw [Nat.cast_sub hf, Nat.cast_one]
    linarith only [Nat.lt_floor_add_one (α*(k:ℝ)/(n:ℝ))]
  have hpenalty : 2*(bands.card:ℝ) ≤ d*(k:ℝ)*Real.log (k:ℝ) := by
    have ht : 2 ≤ d*Real.log (k:ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ hd).mp hlogd
    have hp := mul_le_mul_of_nonneg_right ht hk₀.le
    nlinarith only [hcard,hp]
  have htotal : α*(k:ℝ)*(∑ n ∈ bands, (n:ℝ)⁻¹) - 2*(bands.card:ℝ) ≤
      ∑ n ∈ bands, ((⌊α*(k:ℝ)/(n:ℝ)⌋₊-1:ℕ):ℝ) := by
    have ht := Finset.sum_le_sum hround
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
      ← Finset.mul_sum] at ht
    simpa only [div_eq_mul_inv, mul_comm (2:ℝ)] using ht
  have hmain := mul_le_mul_of_nonneg_left hkSum (mul_nonneg hα.le hk₀.le)
  change _ ≤ ∑ n ∈ bands, _
  apply le_trans _ htotal
  have he : α*(k:ℝ)*((1/2-ε)*Real.log (k:ℝ)) =
      a*(k:ℝ)*Real.log (k:ℝ)+d*(k:ℝ)*Real.log (k:ℝ) := by unfold d; ring
  rw [he] at hmain
  linarith only [hmain,hpenalty]

#print axioms phiOscillation_band_counts

end Nuttall
