import Nuttall.DeficitIPhysicalEndpointChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Nuttall.DeficitI

open Complex Set MeasureTheory PhaseGraphSlope EndpointPositivity AnalyticEndpointChart
open scoped ComplexConjugate Interval
noncomputable section

/-- The exact physical multiplier commutes with reflection, including
its real-interval integral term. -/
theorem phaseM_height_reflection (u h R eps : ℝ) (w : ℂ) :
    phaseM u h R eps (conj w) = conj (phaseM u h R eps w) := by
  have H (t : ℝ) : phaseDenom u h (conj w) t = conj (phaseDenom u h w t) := by
    simp [phaseDenom,map_add,map_mul]
  have hi : (∫ t in (0:ℝ)..1, (phaseDenom u h (conj w) t)⁻¹) =
      ∫ t in (0:ℝ)..1, conj ((phaseDenom u h w t)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [H, Complex.conj_inv]
  unfold phaseM
  rw [hi, intervalIntegral.intervalIntegral_conj]
  simp only [Complex.conj_inv, map_add, map_mul, Complex.conj_ofReal]

private theorem physical_rootFactor_height_reflection {c B x : ℂ}
    (hx : 0 < (1+x/c).re) :
    rootFactor (conj c) (conj B) (conj x) = conj (rootFactor c B x) := by
  have ha : (1+x/c).arg ≠ Real.pi := fun h =>
    (not_lt_of_ge hx.le) (Complex.arg_eq_pi_iff.mp h).1
  unfold rootFactor
  have H : 1+conj x/conj c = conj (1+x/c) := by simp
  rw [H, Complex.log_conj _ ha]
  simp only [map_mul, ← Complex.exp_conj, map_div₀, Complex.conj_ofNat]

private theorem physical_endpoint_Q_height_reflection
    {Hplus Hminus : ℂ → ℂ} {x : ℂ}
    (hH : ∀ t ∈ Icc (0:ℝ) 1,
      Hminus ((t:ℂ)^2*conj x) = conj (Hplus ((t:ℂ)^2*x))) :
    chartQ Hminus (conj x) = conj (chartQ Hplus x) := by
  have hi : (∫ t in (0:ℝ)..1, (t:ℂ)^2*Hminus ((t:ℂ)^2*conj x)) =
      ∫ t in (0:ℝ)..1, conj ((t:ℂ)^2*Hplus ((t:ℂ)^2*x)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    dsimp only
    rw [hH t ht]
    simp
  unfold chartQ radialJ
  rw [hi, intervalIntegral.intervalIntegral_conj]
  simp [map_mul,map_div₀,Complex.conj_ofNat]

/-- Formula for the actual physical forward charts from the endpoint
construction, with opposite signs in the endpoint and in κ. No
reference to independently chosen inverses is needed. The guards are
exactly the two principal-log slit guards on the upper radial segment. -/
theorem physical_endpoint_chart_height_reflection
    (a b u h R eps : ℝ) (x : ℂ) :
    let A := endpointPoint a b 1
    let C := 2*(A-(a:ℂ))
    let H := endpointH C (endpointFactor b 1) (fun ξ => phaseM u h R eps (A+ξ))
    let Am := endpointPoint a b (-1)
    let Cm := 2*(Am-(a:ℂ))
    let Hm := endpointH Cm (endpointFactor b (-1)) (fun ξ => phaseM u h R eps (Am+ξ))
    let κ := (Real.pi:ℂ)*I
    (∀ t ∈ Icc (0:ℝ) 1, 0 < (1+((t:ℂ)^2*x)/C).re) →
    0 < (chartQ H x).re →
    chartL Hm (-κ) (conj x) = conj (chartL H κ x) := by
  intro A C H Am Cm Hm κ hRoot hQ
  have hA : Am = conj A := by
    apply Complex.ext <;> simp [A,Am,endpointPoint]
  have hC : Cm = conj C := by
    dsimp only [Cm,C]
    rw [hA]
    simp [map_mul,map_sub,Complex.conj_ofNat]
  have hB : endpointFactor b (-1) = conj (endpointFactor b 1) := by
    apply Complex.ext <;> simp [endpointFactor]
  have hH (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Hm ((t:ℂ)^2*conj x) = conj (H ((t:ℂ)^2*x)) := by
    have hy : (t:ℂ)^2*conj x = conj ((t:ℂ)^2*x) := by simp
    dsimp only [Hm, H, endpointH]
    rw [hA, hC, hB, hy, physical_rootFactor_height_reflection (hRoot t ht),
      ← map_add, phaseM_height_reflection]
    simp only [map_mul]
  have hQr := physical_endpoint_Q_height_reflection hH
  have harg : (chartQ H x).arg ≠ Real.pi := fun ha =>
    (not_lt_of_ge hQ.le) (Complex.arg_eq_pi_iff.mp ha).1
  have hk : -κ = conj κ := by simp [κ,map_mul,Complex.conj_I]
  unfold chartL chartScale
  rw [hQr, hk, Complex.log_conj _ harg]
  simp only [map_mul,map_pow, ← Complex.exp_conj,map_sub,map_div₀,Complex.conj_ofNat]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.phaseM_height_reflection
#print axioms Nuttall.DeficitI.physical_endpoint_chart_height_reflection
