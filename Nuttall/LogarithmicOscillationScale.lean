import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Nuttall

open Filter
open scoped Topology

/-- For a rate a and a coefficient C with aC > 1, the natural
floor of C r / log r eventually gives enough oscillations at rate a. -/
theorem eventually_exists_logarithmic_oscillation_index {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hac : 1 < a*C) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ k : ℕ, K ≤ k ∧ k < r ∧
      (k:ℝ) ≤ C*(r:ℝ)/Real.log (r:ℝ) ∧ (r:ℝ) < a*(k:ℝ)*Real.log (k:ℝ) := by
  let b : ℝ := (1 + 1/(a*C))/2
  have hb₀ : 0 < b := by dsimp [b]; positivity
  have hb₁ : b < 1 := by
    have : 1/(a*C) < 1 := (div_lt_one (by positivity)).2 hac
    dsimp [b]; linarith
  have habC : 1 < a*b*C := by
    calc
      _ < (a*C+1)/2 := by linarith
      _ = _ := by dsimp [b]; field_simp
  let D : ℝ := (C + 1/(a*b))/2
  have hD₀ : 0 < D := by dsimp [D]; positivity
  have hD : D < C := by
    have hab : 0 < a*b := by positivity
    have : 1/(a*b) < C := (div_lt_iff₀ hab).2 (by linarith only [habC, mul_comm C (a*b)])
    dsimp [D]; linarith
  have hprod : 1 < a*b*D := by
    calc
      _ < (a*b*C+1)/2 := by linarith
      _ = _ := by dsimp [D]; field_simp
  have hlog : ∀ᶠ x : ℝ in atTop, C < Real.log x :=
    (tendsto_atTop.1 Real.tendsto_log_atTop (C+1)).mono (fun _ h => by linarith)
  have hpow : ∀ᶠ x : ℝ in atTop, (K:ℝ) ≤ x^b :=
    tendsto_atTop.1 (tendsto_rpow_atTop hb₀) (K:ℝ)
  have hsmall : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ D*‖x^(1-b)‖ :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hb₁)).bound hD₀
  have hmargin : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (C-D)*‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (sub_pos.mpr hD)
  have hmesh : ∀ᶠ x : ℝ in atTop, ∃ k : ℕ, K ≤ k ∧ (k:ℝ) < x ∧
      (k:ℝ) ≤ C*x/Real.log x ∧ x < a*(k:ℝ)*Real.log (k:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℝ), hlog, hpow, hsmall, hmargin]
      with x hx hl hK hs hm
    have hl₀ := hC.trans hl
    let k : ℕ := ⌊C*x/Real.log x⌋₊
    have hk₁ : (k:ℝ) ≤ C*x/Real.log x := Nat.floor_le (by positivity)
    have hk₀ : D*x/Real.log x ≤ (k:ℝ) := by
      have hfloor : C*x/Real.log x < (k:ℝ)+1 := Nat.lt_floor_add_one _
      have hm' : Real.log x ≤ (C-D)*x := by
        simpa only [Real.norm_of_nonneg hl₀.le, Real.norm_of_nonneg hx.le] using hm
      have hdiv : 1 ≤ (C-D)*x/Real.log x := (le_div_iff₀ hl₀).2 (by simpa using hm')
      rw [sub_mul, sub_div] at hdiv
      linarith
    have hxpow : 0 < x^b := Real.rpow_pos_of_pos hx _
    have hpowle : x^b ≤ (k:ℝ) := by
      apply le_trans _ hk₀
      apply (le_div_iff₀ hl₀).2
      have hs' : Real.log x ≤ D*x^(1-b) := by
        simpa only [Real.norm_of_nonneg hl₀.le,
          Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] using hs
      calc
        _ ≤ x^b*(D*x^(1-b)) := mul_le_mul_of_nonneg_left hs' hxpow.le
        _ = D*(x^b*x^(1-b)) := by ring
        _ = D*x := by rw [← Real.rpow_add hx, show b+(1-b) = 1 by ring, Real.rpow_one]
    have hkpos := hxpow.trans_le hpowle
    have hlogk : b*Real.log x ≤ Real.log (k:ℝ) := by
      rw [← Real.log_rpow hx]
      exact Real.log_le_log hxpow hpowle
    refine ⟨k, ?_, hk₁.trans_lt ((div_lt_iff₀ hl₀).2
      (by simpa only [mul_comm (Real.log x) x] using mul_lt_mul_of_pos_right hl hx)), hk₁, ?_⟩
    · exact_mod_cast hK.trans hpowle
    calc
      x < (a*b*D)*x := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hprod hx
      _ = a*(D*x/Real.log x)*(b*Real.log x) := by field_simp
      _ ≤ a*(k:ℝ)*Real.log (k:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hk₀ ha.le) hlogk (by positivity)
          (mul_nonneg ha.le hkpos.le)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hmesh] with r hr
  obtain ⟨k, hK, hkr, hC, hs⟩ := hr
  exact ⟨k, hK, by exact_mod_cast hkr, hC, hs⟩

#print axioms eventually_exists_logarithmic_oscillation_index

end Nuttall
