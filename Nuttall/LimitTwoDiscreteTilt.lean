import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Nuttall.LimitTwoDiscreteWeightMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

/-! Discrete, rather than differentiated, control of the first-mode
weight ratios in §5.4. -/
namespace Nuttall.LimitTwo
open scoped BigOperators

noncomputable def tiltedWeights {ι : Type*} [Fintype ι] (p x : ι → ℝ) (D : ℝ) : ι → ℝ :=
  fun i => p i*(D-x i)/(D-finiteMean p x)

theorem tiltedWeights_sum {ι : Type*} [Fintype ι] (p x : ι → ℝ) (D : ℝ)
    (h₁ : ∑ i, p i = 1) (hD : finiteMean p x < D) : ∑ i, tiltedWeights p x D i = 1 := by
  simp only [tiltedWeights, div_eq_mul_inv, ← Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib, h₁, one_mul]
  change (D-finiteMean p x)/(D-finiteMean p x) = 1
  exact div_self (sub_pos.mpr hD).ne'

theorem tiltedWeights_mean_eq {ι : Type*} [Fintype ι] (p x : ι → ℝ) (D : ℝ)
    (h₁ : ∑ i, p i = 1) (hD : finiteMean p x < D) :
    finiteMean (tiltedWeights p x D) x =
      finiteMean p x - finiteVariance p x / (D-finiteMean p x) := by
  let m := finiteMean p x
  let s := finiteMean p (fun i => (x i)^2)
  have hNZ : D-m ≠ 0 := (sub_pos.mpr hD).ne'
  have E (i : ι) : tiltedWeights p x D i * x i =
      (D*(p i*x i)-p i*x i^2)/(D-m) := by
    unfold tiltedWeights
    rw [div_mul_eq_mul_div]
    ring
  unfold finiteMean at *
  simp_rw [E, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (D*m-s)/(D-m) = m-finiteVariance p x/(D-m)
  rw [finiteVariance_eq_second_sub p x h₁]
  change (D*m-s)/(D-m) = m-(s-m^2)/(D-m)
  field_simp
  ring

/-- Difference of neighboring ratios taking account of the tilted
mean. This exact expression contains only two nonnegative terms. -/
theorem discrete_tilt_ratio_step (D m v : ℝ)
    (hD : 0 < D) (hm : m < D) :
    (1-(m-v/(D-m))/(D+1)) - (1-m/D) =
      m/(D*(D+1)) + v/((D-m)*(D+1)) := by
  have h₁ : D+1 ≠ 0 := by positivity
  have h₂ : D-m ≠ 0 := (sub_pos.mpr hm).ne'
  field_simp [hD.ne']
  ring

private theorem log_diff_le_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b-a)/a := by
  rw [← Real.log_div hb.ne' ha.ne']
  have H := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rwa [sub_div, div_self ha.ne']

/-- The two logarithmic finite-difference bounds in (5.4) for the
positive weights, assuming the already bounded mean and variance. -/
theorem discrete_tilt_log_bounds {L D u m v : ℝ}
    (hL : 0 < L) (hLD : L ≤ D) (hu : 0 ≤ u) (huL : u ≤ L/2)
    (hm0 : 0 ≤ m) (hm : m ≤ u) (hv0 : 0 ≤ v) (hv : v ≤ u) :
    let r := 1-m/D
    let s := 1-(m-v/(D-m))/(D+1)
    |Real.log r| ≤ 2*u/L ∧
      0 ≤ Real.log s - Real.log r ∧ Real.log s - Real.log r ≤ 6*u/L^2 := by
  dsimp only
  let r := 1-m/D
  let s := 1-(m-v/(D-m))/(D+1)
  have hD : 0 < D := hL.trans_le hLD
  have hmD : m < D := by linarith
  have hmR : 0 ≤ m/D := div_nonneg hm0 hD.le
  have hR : 1/2 ≤ r := by
    have H : m/D ≤ 1/2 := (div_le_iff₀ hD).mpr (by linarith)
    dsimp [r]
    linarith
  have hr : 0 < r := by linarith
  have hR1 : r ≤ 1 := by dsimp [r]; linarith
  have E := discrete_tilt_ratio_step D m v hD hmD
  change s-r = _ at E
  have hp₁ : 0 < D*(D+1) := by positivity
  have hp₂ : 0 < (D-m)*(D+1) := mul_pos (sub_pos.mpr hmD) (by positivity)
  have hs : r ≤ s := by
    apply sub_nonneg.mp
    rw [E]
    exact add_nonneg (div_nonneg hm0 hp₁.le) (div_nonneg hv0 hp₂.le)
  have hsp := hr.trans_le hs
  have hLog : Real.log s - Real.log r ≤ (s-r)/r := log_diff_le_div hr hsp
  have huLdiv : m/D ≤ u/L := by
    exact (div_le_div_of_nonneg_right hm hD.le).trans (div_le_div_of_nonneg_left hu hL hLD)
  have hrat : (1-r)/r ≤ 2*u/L := by
    have H : 1-r ≤ u/L := by dsimp [r]; linarith
    calc
      _ ≤ (1-r)/(1/2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hR1) (by norm_num) hR
      _ = 2*(1-r) := by ring
      _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)
  have hdiv1 : m/(D*(D+1)) ≤ u/L^2 := by
    refine (div_le_div_of_nonneg_right hm hp₁.le).trans ?_
    apply div_le_div_of_nonneg_left hu (sq_pos_of_pos hL)
    rw [sq]
    gcongr; linarith
  have hdiv2 : v/((D-m)*(D+1)) ≤ 2*u/L^2 := by
    refine (div_le_div_of_nonneg_right hv hp₂.le).trans ?_
    have H : (L^2)/2 ≤ (D-m)*(D+1) := by
      calc
        _ = (L/2)*L := by ring
        _ ≤ _ := by
          exact mul_le_mul (by linarith) (by linarith) hL.le (by linarith)
    calc
      _ ≤ u/(L^2/2) := div_le_div_of_nonneg_left hu (by positivity) H
      _ = _ := by ring
  have hstep : s-r ≤ 3*u/L^2 := by
    rw [E]
    calc
      _ ≤ u/L^2 + 2*u/L^2 := add_le_add hdiv1 hdiv2
      _ = _ := by ring
  have hstep' : (s-r)/r ≤ 6*u/L^2 := by
    calc
      _ ≤ (s-r)/(1/2) := div_le_div_of_nonneg_left (sub_nonneg.mpr hs) (by norm_num) hR
      _ = 2*(s-r) := by ring
      _ ≤ _ := by
        calc
          _ ≤ 2*(3*u/L^2) := mul_le_mul_of_nonneg_left hstep (by norm_num)
          _ = _ := by ring
  change |Real.log r| ≤ _ ∧ 0 ≤ Real.log s - Real.log r ∧ _
  refine ⟨?_, sub_nonneg.mpr (Real.log_le_log hr hs), hLog.trans hstep'⟩
  rw [abs_of_nonpos (Real.log_nonpos hr.le hR1)]
  have H := log_diff_le_div hr zero_lt_one
  rw [Real.log_one, zero_sub] at H
  exact H.trans hrat

#print axioms tiltedWeights_sum
#print axioms tiltedWeights_mean_eq
#print axioms discrete_tilt_ratio_step
#print axioms discrete_tilt_log_bounds
end Nuttall.LimitTwo
