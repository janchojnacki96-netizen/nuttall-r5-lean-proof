import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Nuttall.DeficitI
open Complex MeasureTheory Set
open scoped Interval
noncomputable section

/-- Flux on either half of a shrinking horizontal cap at the real
projection of a physical tip. The horizontal parametrization is
unit speed (direction ±1). No estimate uses the vertical offset
in the denominator of the root singularity, so the bound is uniform
as the cap approaches the event level. -/
theorem physical_horizontal_tip_halfcap_weighted_flux_bound
    (A w : ℂ) (H : ℂ→ℂ) (η r C d : ℝ) (right : Bool)
    (hr : 0≤r) (hC : 0≤C) (hd : 0<d) :
    let point := fun s : ℝ => A + (if right then (s:ℂ) else -(s:ℂ)) + (η:ℂ)*I
    let f := fun s : ℝ => H (point s)/(point s-w)
    IntervalIntegrable f volume 0 r →
    (∀ s∈Ioo 0 r, d≤‖point s-w‖) →
    (∀ s∈Ioo 0 r, ‖H (point s)‖≤C*‖point s-A‖^(-(1/2):ℝ)) →
    ‖∫ s in 0..r, f s‖≤(2*C/d)*r^(1/2:ℝ) := by
  intro point f hf hSep hH
  have hi : IntervalIntegrable (fun s : ℝ => (C/d)*s^(-(1/2):ℝ)) volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1<(-(1/2):ℝ))).const_mul (C/d)
  have hb (s : ℝ) (hs : s∈Ioo 0 r) : ‖f s‖≤(C/d)*s^(-(1/2):ℝ) := by
    have hHor : s≤‖point s-A‖ := by
      have hRe : (point s-A).re = if right then s else -s := by
        cases right <;> simp [point,Complex.add_re,Complex.sub_re,Complex.mul_re]
      have hAbs : |(point s-A).re|=s := by
        rw [hRe]
        cases right <;> simp [abs_of_pos hs.1]
      calc
        s = |(point s-A).re| := hAbs.symm
        _ ≤ ‖point s-A‖ := Complex.abs_re_le_norm (point s-A)
    have hP := Real.rpow_le_rpow_of_nonpos hs.1 hHor (by norm_num : (-(1/2):ℝ)≤0)
    have hK := hSep s hs
    have hN : ‖H (point s)‖≤C*s^(-(1/2):ℝ) :=
      (hH s hs).trans (mul_le_mul_of_nonneg_left hP hC)
    have hk0 : 0<‖point s-w‖ := hd.trans_le hK
    change ‖H (point s)/(point s-w)‖≤_
    rw [norm_div]
    calc
      _ ≤ (C*s^(-(1/2):ℝ))/‖point s-w‖ := div_le_div_of_nonneg_right hN hk0.le
      _ ≤ (C*s^(-(1/2):ℝ))/d :=
        div_le_div_of_nonneg_left (mul_nonneg hC (Real.rpow_nonneg hs.1.le _)) hd hK
      _ = _ := by ring
  calc
    ‖∫ s in 0..r, f s‖ ≤ ∫ s in 0..r, ‖f s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hr
    _ ≤ ∫ s in 0..r, (C/d)*s^(-(1/2):ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hf.norm hi hb
    _ = (2*C/d)*r^(1/2:ℝ) := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by norm_num))]
      norm_num [Real.zero_rpow] <;> ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_horizontal_tip_halfcap_weighted_flux_bound
