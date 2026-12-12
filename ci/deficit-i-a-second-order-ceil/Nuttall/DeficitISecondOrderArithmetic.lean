import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! The integer pullback for the second-order deficit window.
The ceiling costs less than one. A fixed gap between the two
denominator constants absorbs that loss before any Wronskian input. -/
namespace Nuttall.DeficitI

open Filter
open scoped Topology

noncomputable section

/-- The order correction in the sign window (not the denominator
in the claimed deficit, which is (1+D)). -/
def secondOrderWindowDenom (δ x : ℝ) : ℝ :=
  Real.log x - Real.log (Real.log x) - Real.log Real.pi + δ

private theorem log_sub_log_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x - Real.log x ≤ y - Real.log y := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hdiv : y / x ≤ y - x + 1 := (div_le_iff₀ hx0).2 (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy)])
  linarith only [hlog, hdiv]

/-- Monotonicity is only needed beyond the first logarithmic threshold. -/
theorem secondOrderWindowDenom_mono {δ x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hL : 1 ≤ Real.log x) :
    secondOrderWindowDenom δ x ≤ secondOrderWindowDenom δ y := by
  have hy : 0 < y := hx.trans_le hxy
  have H := log_sub_log_mono hL ((Real.log_le_log_iff hx hy).2 hxy)
  unfold secondOrderWindowDenom
  linarith only [H]

private theorem secondOrderDenom_bounds (δ : ℝ) :
    ∀ᶠ r : ℕ in atTop,
      1 ≤ Real.log (r : ℝ) ∧
      4 ≤ 1 + secondOrderWindowDenom δ (r : ℝ) ∧
      1 + secondOrderWindowDenom δ (r : ℝ) ≤ 2 * Real.log (r : ℝ) := by
  have hL : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto
      (fun r : ℕ => Real.log (Real.log (r : ℝ)) / Real.log (r : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  let C := (1 : ℝ) - Real.log Real.pi + δ
  filter_upwards [hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hL.eventually (eventually_ge_atTop (2 * (4 - C))),
    hL.eventually (eventually_ge_atTop C),
    (tendsto_order.1 hLL).2 (1/2) (by norm_num)] with r h1 hbig hC hr
  have hLp : 0 < Real.log (r : ℝ) := zero_lt_one.trans_le h1
  have hLL₁ : Real.log (Real.log (r : ℝ)) < (1/2 : ℝ) * Real.log (r : ℝ) :=
    (div_lt_iff₀ hLp).1 hr
  have hLL₀ := Real.log_nonneg h1
  dsimp only [C] at hbig hC
  unfold secondOrderWindowDenom
  exact ⟨h1, by linarith only [hbig, hLL₁], by linarith only [hC, hLL₀]⟩

/-- A fixed positive margin between `δ` and `η` covers the ceiling
loss. This is purely arithmetic and asymptotic; it says nothing
about the availability of the larger Wronskian sign window. -/
theorem eventually_secondOrderRankPullback {δ η : ℝ} (hδη : δ < η) (Q : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ q : ℕ,
      Q ≤ q ∧
      r ≤ q + ⌊(q : ℝ) / secondOrderWindowDenom δ (q : ℝ)⌋₊ ∧
      (r : ℝ) / (1 + secondOrderWindowDenom η (r : ℝ)) ≤ (r : ℝ) - (q : ℝ) := by
  obtain ⟨Q₀, hDenom⟩ := eventually_atTop.1 (secondOrderDenom_bounds δ)
  let Q₁ := max Q₀ (max Q 1)
  have hLogSq : Tendsto (fun r : ℕ => Real.log (r : ℝ)^2 / (r : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hmargin : 0 < (η - δ) / 4 := div_pos (sub_pos.mpr hδη) (by norm_num)
  filter_upwards [secondOrderDenom_bounds δ, secondOrderDenom_bounds η,
    (tendsto_order.1 hLogSq).2 ((η - δ)/4) hmargin,
    eventually_ge_atTop (4 : ℕ), eventually_ge_atTop (2 * Q₁)] with r hδ hη hSmall hr4 hrQ
  let A := 1 + secondOrderWindowDenom δ (r : ℝ)
  let B := 1 + secondOrderWindowDenom η (r : ℝ)
  let n : ℕ := ⌈(r : ℝ) / B⌉₊
  let q : ℕ := r - n
  have hr4R : (4 : ℝ) ≤ r := by exact_mod_cast hr4
  have hr0 : (0 : ℝ) < r := by linarith only [hr4R]
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) hδ.2.1
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) hη.2.1
  have hnLo : (r : ℝ)/B ≤ (n : ℝ) := Nat.le_ceil _
  have hnHi : (n : ℝ) < (r : ℝ)/B + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hr0.le hB0.le)
  have hnHalf : 2 * n ≤ r := by
    have H : (r : ℝ)/B ≤ (r : ℝ)/4 :=
      div_le_div_of_nonneg_left hr0.le (by norm_num) hη.2.1
    exact_mod_cast (show (2 : ℝ) * (n : ℝ) ≤ (r : ℝ) by linarith only [H, hnHi, hr4R])
  have hnR : n ≤ r := by omega
  have hqQ₁ : Q₁ ≤ q := by dsimp [q]; omega
  have hqQ : Q ≤ q := ((le_max_left Q 1).trans (le_max_right Q₀ _)).trans hqQ₁
  have hqQ₀ : Q₀ ≤ q := (le_max_left Q₀ _).trans hqQ₁
  have hq1 : 1 ≤ q := ((le_max_right Q 1).trans (le_max_right Q₀ _)).trans hqQ₁
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast (Nat.sub_le r n)
  have hqDen := hDenom q hqQ₀
  let D := secondOrderWindowDenom δ (q : ℝ)
  have hD4 : 4 ≤ 1 + D := hqDen.2.1
  have hD0 : 0 < D := by linarith only [hD4]
  have hDA : 1 + D ≤ A :=
    add_le_add (le_refl (1 : ℝ)) (secondOrderWindowDenom_mono hq0 hqr hqDen.1)
  have hAB : A * B ≤ (2 * Real.log (r : ℝ)) * (2 * Real.log (r : ℝ)) :=
    mul_le_mul hδ.2.2 hη.2.2 hB0.le (by linarith only [hδ.1])
  have hS := (div_lt_iff₀ hr0).1 hSmall
  have hGap : A * B ≤ (r : ℝ) * (η - δ) := by
    nlinarith only [hAB, hS]
  have hBdiff : B = A + (η - δ) := by
    dsimp [A, B, secondOrderWindowDenom]
    ring
  have hSep : ((r : ℝ)/B + 1) * A * B ≤ (r : ℝ)*B := by
    calc
      ((r : ℝ)/B + 1) * A * B = (((r : ℝ)/B) * B) * A + A * B := by ring
      _ = (r : ℝ) * A + A * B := by rw [div_mul_cancel₀ _ hB0.ne']
      _ ≤ (r : ℝ) * A + (r : ℝ) * (η - δ) := add_le_add (le_refl _) hGap
      _ = (r : ℝ) * B := by rw [hBdiff]; ring
  have hCancel : ((r : ℝ)/B + 1) * A ≤ (r : ℝ) := by
    by_contra! hbad
    exact (not_lt_of_ge hSep) (mul_lt_mul_of_pos_right hbad hB0)
  have hnA : (n : ℝ) ≤ (r : ℝ)/A := hnHi.le.trans
    ((le_div_iff₀ hA0).2 hCancel)
  have hnD : (n : ℝ) ≤ (r : ℝ)/(1 + D) :=
    hnA.trans (div_le_div_of_nonneg_left hr0.le (by positivity) hDA)
  have hsum : q + n = r := Nat.sub_add_cancel hnR
  have hsumR : (q : ℝ) + (n : ℝ) = r := by exact_mod_cast hsum
  have hnBound : (n : ℝ) ≤ (q : ℝ) / D := by
    apply (le_div_iff₀ hD0).2
    have H := (le_div_iff₀ (show 0 < 1 + D by positivity)).1 hnD
    rw [mul_add, mul_one, ← hsumR] at H
    linarith only [H]
  have hnFloor : n ≤ ⌊(q : ℝ)/D⌋₊ := Nat.le_floor hnBound
  refine ⟨q, hqQ, ?_, ?_⟩
  · change r ≤ q + ⌊(q : ℝ)/D⌋₊
    omega
  · change (r : ℝ)/B ≤ (r : ℝ) - (q : ℝ)
    linarith only [hnLo, hsumR]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.secondOrderWindowDenom_mono
#print axioms Nuttall.DeficitI.eventually_secondOrderRankPullback
