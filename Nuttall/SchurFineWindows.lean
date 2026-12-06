import Nuttall.SchurNodeArguments
import Nuttall.ShiftParityLogWindows

namespace Nuttall

open W5
open Set

private def schurFineWindowInverseLogSq (n : ℕ) : QInterval := (schurLogSqBox n).inversePositive

private theorem schurFineWindowInverseLogSq_contains {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 101)
    (hl : 0 < (schurLogSqBox n).lo) :
    (schurFineWindowInverseLogSq n).ContainsReal (1/(Real.log (n:ℝ))^2) := by
  let L : QInterval := ⟨(schurFineLogUnits n:ℚ)/schurFineLogScale,
    ((schurFineLogUnits n:ℚ)+1)/schurFineLogScale⟩
  have H : L.ContainsReal (Real.log (n:ℝ)) := by
    simpa only [L,QInterval.ContainsReal,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
      using schurFineLogUnits_bounds hn hN
  have Hs : (schurLogSqBox n).ContainsReal ((Real.log (n:ℝ))^2) := by
    change (L.mul L).ContainsReal _
    simpa only [pow_two] using (QInterval.mul_containsReal H H)
  simpa only [schurFineWindowInverseLogSq,one_div] using QInterval.inversePositive_containsReal Hs hl

private def schurQuarterBox (K p : ℕ) : QInterval :=
  let a := schurFineWindowInverseLogSq (K+1)
  let b := schurFineWindowInverseLogSq K
  let c : ℚ := (p:ℚ)/4
  (⟨1-c,1-c⟩ : QInterval).mul a |>.add ((⟨c,c⟩ : QInterval).mul b)

private theorem schurQuarterBox_contains {K p : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 100)
    (hlogs : 0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo) :
    (schurQuarterBox K p).ContainsReal (schurVQuarter (schurVLow K) (schurVHigh K) p) := by
  let c : ℚ := (p:ℚ)/4
  have ha : (schurFineWindowInverseLogSq (K+1)).ContainsReal (schurVLow K) := by
    simpa only [schurVLow,Nat.cast_add,Nat.cast_one] using
      schurFineWindowInverseLogSq_contains (by omega : 2 ≤ K+1) (by omega : K+1 ≤ 101) hlogs.2
  have hb : (schurFineWindowInverseLogSq K).ContainsReal (schurVHigh K) :=
    schurFineWindowInverseLogSq_contains hK (by omega) hlogs.1
  have ht (x : ℚ) : (⟨x,x⟩ : QInterval).ContainsReal (x:ℝ) := ⟨le_rfl,le_rfl⟩
  have H := QInterval.add_containsReal (QInterval.mul_containsReal (ht (1-c)) ha)
    (QInterval.mul_containsReal (ht c) hb)
  change (schurQuarterBox K p).ContainsReal (((1-c:ℚ):ℝ)*schurVLow K + (c:ℝ)*schurVHigh K) at H
  have he : (((1-c:ℚ):ℝ)*schurVLow K + (c:ℝ)*schurVHigh K) =
      schurVQuarter (schurVLow K) (schurVHigh K) p := by
    unfold c schurVQuarter
    push_cast
    ring
  exact he ▸ H

/-- Validate outward logarithmic bounds for the same inverse-square
cell used by signed Legendre interpolation. -/
def schurFineWindowCheck (J K p lo hi : ℕ) : Bool :=
  let a := (schurQuarterBox K p).lo
  let b := (schurQuarterBox K (p+1)).hi
  decide (0 < (schurLogSqBox K).lo ∧ 0 < (schurLogSqBox (K+1)).lo ∧
    0 < a ∧ (lo:ℚ)^2*b ≤ (J:ℚ)^2 ∧ (J:ℚ)^2 ≤ (hi:ℚ)^2*a)

theorem schurFineWindowCheck_sound {J K p lo hi : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 100)
    (hc : schurFineWindowCheck J K p lo hi = true) {u : ℝ} (hu : 0 < u)
    (hv : schurV u ∈ Icc (schurVQuarter (schurVLow K) (schurVHigh K) p)
                        (schurVQuarter (schurVLow K) (schurVHigh K) (p+1))) :
    (lo:ℝ) ≤ (J:ℝ)*(2*u) ∧ (J:ℝ)*(2*u) ≤ (hi:ℝ) := by
  simp only [schurFineWindowCheck,decide_eq_true_eq] at hc
  obtain ⟨hlog₀,hlog₁,ha,hl,hh⟩ := hc
  let a := (schurQuarterBox K p).lo
  let b := (schurQuarterBox K (p+1)).hi
  have hl' : (lo:ℝ)^2*(b:ℝ) ≤ (J:ℝ)^2 := by exact_mod_cast hl
  have hh' : (J:ℝ)^2 ≤ (hi:ℝ)^2*(a:ℝ) := by exact_mod_cast hh
  have hL := (schurQuarterBox_contains (p:=p) hK hK' ⟨hlog₀,hlog₁⟩).1.trans hv.1
  have hH := hv.2.trans (schurQuarterBox_contains (p:=p+1) hK hK' ⟨hlog₀,hlog₁⟩).2
  have hprod : schurV u*(2*u)^2 = 1 := by unfold schurV; field_simp [hu.ne']
  have h₂ : 0 < (2*u)^2 := by positivity
  have hls : (lo:ℝ)^2 ≤ ((J:ℝ)*(2*u))^2 := by
    have H := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hH (sq_nonneg (lo:ℝ))).trans hl') h₂.le
    rw [mul_pow]
    linear_combination H - (lo:ℝ)^2*hprod
  have hhs : ((J:ℝ)*(2*u))^2 ≤ (hi:ℝ)^2 := by
    have H := mul_le_mul_of_nonneg_right
      (hh'.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg (hi:ℝ)))) h₂.le
    rw [mul_pow]
    linear_combination H + (hi:ℝ)^2*hprod
  exact ⟨(sq_le_sq₀ (by positivity) (by positivity)).mp hls,
    (sq_le_sq₀ (by positivity) (by positivity)).mp hhs⟩

#print axioms schurFineWindowCheck_sound

end Nuttall
