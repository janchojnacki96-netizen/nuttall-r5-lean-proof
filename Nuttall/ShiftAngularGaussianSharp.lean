import Nuttall.ShiftAngularGaussian
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Nuttall

open MeasureTheory Set intervalIntegral
open scoped Real

private theorem integral_gaussian_quadratic_le {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    (∫ y in (0:ℝ)..v, (1+y^2)*Real.exp (-a*y^2)) ≤
      (1+1/(2*a))*(Real.sqrt (π/a)/2) := by
  let F := fun y : ℝ => Real.exp (-a*y^2)
  let Q := fun y : ℝ => y^2*F y
  let P := fun y : ℝ => y*F y
  have hc : Continuous F := by unfold F; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  have hder (y : ℝ) : HasDerivAt P (F y-(2*a)*Q y) y := by
    have h := (hasDerivAt_id y).mul (((hasDerivAt_id y).pow 2).const_mul (-a)).exp
    convert h using 1
    · funext z
      rfl
    · dsimp [F, Q]
      ring
  have hQc : Continuous (fun y : ℝ => (2*a)*Q y) := continuous_const.mul hq
  have hIBP : (∫ y in (0:ℝ)..v, F y-(2*a)*Q y) = P v-P 0 := integral_eq_sub_of_hasDerivAt (a := 0) (b := v) (fun y _ => hder y)
    ((hc.sub hQc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (hQc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hIBP
  have hP : 0 ≤ P v-P 0 := by
    dsimp [P]
    rw [zero_mul, sub_zero]
    exact mul_nonneg hv (Real.exp_nonneg _)
  have hQint : (∫ y in (0:ℝ)..v, Q y) ≤ (∫ y in (0:ℝ)..v, F y)/(2*a) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*a)).2
    linarith only [hIBP,hP]
  have hFint : (∫ y in (0:ℝ)..v, F y) ≤ Real.sqrt (π/a)/2 := by
    rw [intervalIntegral.integral_of_le hv, ← integral_gaussian_Ioi]
    exact setIntegral_mono_set ((integrable_exp_neg_mul_sq ha).integrableOn)
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
      (Ioc_subset_Ioi_self.eventuallySubset)
  change (∫ y in (0:ℝ)..v, (1+y^2)*F y) ≤ _
  rw [show (fun y : ℝ => (1+y^2)*F y) = (fun y => F y+Q y) by
    funext y
    dsimp [Q]
    ring]
  rw [integral_add (hc.intervalIntegrable _ _) (hq.intervalIntegrable _ _)]
  calc
    _ ≤ (∫ y in (0:ℝ)..v, F y) + (∫ y in (0:ℝ)..v, F y)/(2*a) :=
      add_le_add le_rfl hQint
    _ = (1+1/(2*a))*(∫ y in (0:ℝ)..v, F y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFint (by positivity)

private theorem cos_mul_one_add_sin_sq_ge_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π/4) :
    1 ≤ Real.cos x*(1+(Real.sin x)^2) := by
  have hp := Real.pi_pos
  have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (x := x) (y := π/4)
    (by linarith) (by linarith) hx'
  rw [Real.sin_pi_div_four] at hm
  have hs₁ := pow_le_pow_left₀ hs hm 2
  rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))] at hs₁
  let S := (Real.sin x)^2
  have S₀ : 0 ≤ S := sq_nonneg _
  have S₁ : S ≤ 1/2 := by dsimp [S]; linarith only [hs₁]
  have S₂ : S^2 ≤ 1/4 := by
    have h := pow_le_pow_left₀ S₀ S₁ 2
    norm_num at h ⊢
    exact h
  have hprod := mul_nonneg S₀ (show 0 ≤ 1-S-S^2 by linarith only [S₁,S₂])
  apply (sq_le_sq₀ (by norm_num : 0 ≤ (1:ℝ)) (by positivity)).1
  rw [mul_pow, show (Real.cos x)^2 = 1-S by
    nlinarith only [Real.sin_sq_add_cos_sq x]]
  change _ ≤ (1-S)*(1+S)^2
  nlinarith only [hprod]

/-- The sharper angular integral bound used on rows with a large Gaussian
parameter. The normalization makes the omitted angular tail at most
exp(-a/2). -/
theorem shiftAngularGaussian_average_sharp {a : ℝ} (ha : 0 < a) :
    (1/(2*π))*(∫ θ in (0:ℝ)..2*π, Real.exp (-a*(Real.cos θ)^2)) ≤
      (1+1/(2*a))/Real.sqrt (π*a)+Real.exp (-a/2) := by
  rw [shiftAngularGaussian_eq_sine_quarter]
  let F := fun θ : ℝ => Real.exp (-a*(Real.sin θ)^2)
  let Q := fun y : ℝ => (1+y^2)*Real.exp (-a*y^2)
  have hc : Continuous F := by unfold F; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  have hπ := Real.pi_pos
  have hz : (0:ℝ) ≤ π/4 := by positivity
  have hh : π/4 ≤ π/2 := by linarith
  have hhead : (∫ θ in (0:ℝ)..π/4, F θ) ≤
      (1+1/(2*a))*(Real.sqrt (π/a)/2) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hz (hc.intervalIntegrable _ _)
      (((hq.comp Real.continuous_sin).mul Real.continuous_cos).intervalIntegrable
          (a := 0) (b := π/4)) (fun θ hθ => show F θ ≤ Q (Real.sin θ)*Real.cos θ by
      dsimp [F,Q]
      have h := cos_mul_one_add_sin_sq_ge_one hθ.1 hθ.2
      calc
        _ = 1 * Real.exp (-a*(Real.sin θ)^2) := by rw [one_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq (by ring))
    refine hmono.trans ?_
    change (∫ θ in (0:ℝ)..π/4, Q (Real.sin θ)*Real.cos θ) ≤ _
    have hcv := integral_comp_mul_deriv (f := Real.sin) (f' := Real.cos) (g := Q)
      (a := 0) (b := π/4) (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn hq
    rw [show (∫ θ in (0:ℝ)..π/4, Q (Real.sin θ)*Real.cos θ) =
        ∫ θ in Real.sin 0..Real.sin (π/4), Q θ from hcv, Real.sin_zero]
    exact integral_gaussian_quadratic_le ha
      (Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith))
  have htail : (∫ θ in π/4..π/2, F θ) ≤ (π/4)*Real.exp (-a/2) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hh (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable (a := π/4) (b := π/2)) (fun θ hθ =>
        show F θ ≤ Real.exp (-a/2) by
          have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π/4) (y := θ)
            (by linarith) hθ.2 hθ.1
          rw [Real.sin_pi_div_four] at hs
          have hs' := pow_le_pow_left₀ (by positivity) hs 2
          rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))] at hs'
          dsimp [F]
          apply Real.exp_le_exp.mpr
          have hp := mul_le_mul_of_nonpos_left hs' (neg_nonpos.mpr ha.le)
          linarith only [hp])
    rw [intervalIntegral.integral_const, show π/2-π/4 = π/4 by ring, smul_eq_mul] at h
    exact h
  change (2/π)*(∫ θ in (0:ℝ)..π/2, F θ) ≤ _
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hroot : Real.sqrt (π/a)/π = 1/Real.sqrt (π*a) := by
    rw [Real.sqrt_div hπ.le, Real.sqrt_mul hπ.le]
    field_simp [(Real.sqrt_pos.2 hπ).ne', (Real.sqrt_pos.2 ha).ne', hπ.ne']
    exact Real.sq_sqrt hπ.le
  calc
    _ ≤ (2/π)*((1+1/(2*a))*(Real.sqrt (π/a)/2)+(π/4)*Real.exp (-a/2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hhead htail) (by positivity)
    _ = (1+1/(2*a))*(Real.sqrt (π/a)/π)+(1/2)*Real.exp (-a/2) := by field_simp [hπ.ne']; ring
    _ ≤ _ := by rw [hroot, mul_one_div]; linarith only [Real.exp_nonneg (-a/2)]

/-- The rational constant used in the scalar table for Gaussian parameter at least 16. -/
theorem shiftAngularGaussian_average_le_585 {a : ℝ} (ha : 16 ≤ a) :
    (1/(2*π))*(∫ θ in (0:ℝ)..2*π, Real.exp (-a*(Real.cos θ)^2)) ≤
      (585/1000:ℝ)/Real.sqrt a := by
  have ha₀ : 0 < a := by linarith
  have hπ := Real.pi_pos
  have hs := Real.sqrt_pos.2 ha₀
  have hmain := shiftAngularGaussian_average_sharp ha₀
  apply hmain.trans
  apply (le_div_iff₀ hs).2
  have hlin : Real.sqrt a ≤ 4+(a-16)/8 := by
    nlinarith only [sq_nonneg (Real.sqrt a-4), Real.sq_sqrt ha₀.le]
  have hexp := Real.add_one_le_exp ((a-16)/2)
  have hsExp : Real.sqrt a ≤ 4*Real.exp ((a-16)/2) := by
    linarith only [hlin, hexp,ha]
  have htail : Real.exp (-a/2)*Real.sqrt a ≤ 4*Real.exp (-8) := by
    calc
      _ ≤ Real.exp (-a/2)*(4*Real.exp ((a-16)/2)) :=
        mul_le_mul_of_nonneg_left hsExp (Real.exp_nonneg _)
      _ = 4*(Real.exp (-a/2)*Real.exp ((a-16)/2)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have he₈ : (2900:ℝ) ≤ Real.exp 8 := by
    rw [show Real.exp 8 = (Real.exp 1)^8 by
      simpa only [Nat.cast_ofNat,mul_one] using Real.exp_nat_mul 1 8]
    exact (show (2900:ℝ) ≤ (271/100:ℝ)^8 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 8)
  have htail' : 4*Real.exp (-8) ≤ 4/2900 := by
    rw [Real.exp_neg, ← one_div, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he₈
  have hπlow : (1772/1000:ℝ) ≤ Real.sqrt π :=
    (Real.le_sqrt (by norm_num) hπ.le).2 (by linarith only [Real.pi_gt_d4])
  have hb : 1+1/(2*a) ≤ 33/32 := by
    have h := one_div_le_one_div_of_le (by norm_num : 0 < (32:ℝ))
      (show (32:ℝ) ≤ 2*a by linarith)
    linarith only [h]
  have he : ((1+1/(2*a))/Real.sqrt (π*a))*Real.sqrt a =
      (1+1/(2*a))/Real.sqrt π := by
    rw [Real.sqrt_mul hπ.le]
    field_simp [hs.ne', (Real.sqrt_pos.2 hπ).ne']
  rw [add_mul, he]
  have hhead : (1+1/(2*a))/Real.sqrt π ≤ (33/32)/(1772/1000) :=
    (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπlow)
  have harr := htail.trans htail'
  linarith only [hhead,harr]

#print axioms shiftAngularGaussian_average_sharp
#print axioms shiftAngularGaussian_average_le_585

end Nuttall
