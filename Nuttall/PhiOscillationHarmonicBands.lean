import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Nuttall

open Set Filter

/-- Integral comparison for the reciprocal sum over the admissible
theta bands, with an explicit rounding loss. -/
theorem phiOscillation_harmonic_bands_lower {k : ℝ}
    (hk : 0 < k) (hlog : 1 ≤ Real.log k)
    (hordered : ⌈Real.log k⌉₊ ≤ ⌊Real.sqrt k/Real.log k⌋₊+1) :
    Real.log k/2-2*Real.log (Real.log k)-Real.log 2 ≤
      ∑ n ∈ Finset.Icc ⌈Real.log k⌉₊ ⌊Real.sqrt k/Real.log k⌋₊, (n:ℝ)⁻¹ := by
  let L := ⌈Real.log k⌉₊
  let U := ⌊Real.sqrt k/Real.log k⌋₊
  have hl : 0 < Real.log k := zero_lt_one.trans_le hlog
  have hL : 0 < (L:ℝ) := hl.trans_le (Nat.le_ceil _)
  have hq : 0 < Real.sqrt k/Real.log k := div_pos (Real.sqrt_pos.2 hk) hl
  have hU : Real.sqrt k/Real.log k ≤ (U:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hLs : (L:ℝ) ≤ 2*Real.log k := by
    have h := Nat.ceil_lt_add_one hl.le
    change (L:ℝ) < Real.log k+1 at h
    linarith
  have hUp : 0 < (U:ℝ)+1 := by positivity
  have hcomp : Real.log (((U:ℝ)+1)/(L:ℝ)) ≤ ∑ n ∈ Finset.Icc L U, (n:ℝ)⁻¹ := by
    calc
      _ = ∫ x in (L:ℝ)..((U+1:ℕ):ℝ), x⁻¹ := by
        have hLn : (L:ℝ) ≤ ((U+1:ℕ):ℝ) := by exact_mod_cast hordered
        rw [integral_inv (by
          rw [Set.uIcc_of_le hLn]
          exact fun h => (not_le_of_gt hL) h.1), Nat.cast_add, Nat.cast_one]
      _ ≤ _ := (inv_antitoneOn_Icc_right <| by exact hL).integral_le_sum_Ico hordered
  have hu := Real.log_le_log hq hU
  have hd := Real.log_le_log hL hLs
  rw [Real.log_div (Real.sqrt_ne_zero'.2 hk) hl.ne', Real.log_sqrt hk.le] at hu
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hl.ne'] at hd
  rw [Real.log_div hUp.ne' hL.ne'] at hcomp
  linarith only [hcomp,hu,hd]

/-- The reciprocal sum over the admissible bands has the asymptotic
lower coefficient 1/2 in front of log k. -/
theorem phiOscillation_harmonic_bands_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop,
      (1/2-ε)*Real.log k ≤
        ∑ n ∈ Finset.Icc ⌈Real.log k⌉₊ ⌊Real.sqrt k/Real.log k⌋₊, (n:ℝ)⁻¹ := by
  have hp : 0 < (1/4:ℝ) := by norm_num
  have hroot := (isLittleO_log_rpow_atTop hp).bound (show 0 < (1:ℝ) by norm_num)
  have hloglog := (Real.isLittleO_log_id_atTop.bound (show 0 < ε/4 by positivity))
  have hloglog' := Real.tendsto_log_atTop.eventually hloglog
  have hlogs := tendsto_atTop.1 Real.tendsto_log_atTop (max 1 (Real.log 2/(ε/2)))
  filter_upwards [hroot,hloglog',hlogs,eventually_gt_atTop (0:ℝ)] with k hkroot hkll hkl hk
  have hlog : 1 ≤ Real.log k := (le_max_left _ _).trans hkl
  have hl : 0 < Real.log k := zero_lt_one.trans_le hlog
  have hroot' : Real.log k ≤ k^(1/4:ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_pos hl, abs_of_pos (Real.rpow_pos_of_pos hk _)] using hkroot
  have hsq := pow_le_pow_left₀ hl.le hroot' 2
  rw [← Real.rpow_mul_natCast hk.le, show (1/4:ℝ)*(2:ℕ) = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow] at hsq
  have hmesh : Real.log k ≤ Real.sqrt k/Real.log k :=
    (le_div_iff₀ hl).mpr (by simpa only [pow_two] using hsq)
  have hordered : ⌈Real.log k⌉₊ ≤ ⌊Real.sqrt k/Real.log k⌋₊+1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_add, Nat.cast_one]
    exact hmesh.trans (Nat.lt_floor_add_one _).le
  have hll : Real.log (Real.log k) ≤ (ε/4)*Real.log k := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hl] at hkll
    exact (le_abs_self _).trans hkll
  have h₂ : Real.log 2 ≤ (ε/2)*Real.log k := by
    have h := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp ((le_max_right _ _).trans hkl)
    simpa only [mul_comm] using h
  exact (show (1/2-ε)*Real.log k ≤
    Real.log k/2-2*Real.log (Real.log k)-Real.log 2 by nlinarith only [hll,h₂]).trans
    (phiOscillation_harmonic_bands_lower hk hlog hordered)

#print axioms phiOscillation_harmonic_bands_lower
#print axioms phiOscillation_harmonic_bands_eventually

end Nuttall
