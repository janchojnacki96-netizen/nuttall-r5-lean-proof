import Nuttall.DeficitICauchyLensEndpointBlock
import Nuttall.DeficitILensEndpointJoins
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-!
Physical contact between the straight Airy collar and its neighboring
angular turn. Both pieces use exactly the same inverse chart, and
the true model radius controls their mutual distance. The claim is
a touching estimate, not a positive uniform gap at their shared node.
No monotonicity of the physical imaginary part on the turn is used.
-/

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- The C and D constructions use the same straight rays with the same
Boolean model labels. The scalar in the real radius is not reversed. -/
theorem d8AiryModelRay_eq (side : Bool) (t : ℝ) :
    lensRay side t = cauchyAiryLensDirection side * (t : ℂ) := by
  rw [lensRay, lensRayDir, lensRay_angle, cauchyAiryLensDirection_arg]
  simp [circleMap, mul_comm]

/-- On one certified physical chart, a difference of model radii is a
lower bound on physical distance up to the exact inverse distortion. -/
theorem PhysicalEndpointInverseCertificate.model_radius_gap
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (hhi : 0 < dhi)
    {p q : ℂ} (hp : p ∈ closedBall (0 : ℂ) S) (hq : q ∈ closedBall (0 : ℂ) S) :
    (‖q‖ - ‖p‖) / ((10/9 : ℝ) * dhi) ≤ ‖D.Z q - D.Z p‖ :=
  (div_le_div_of_nonneg_right (norm_sub_norm_le q p) (by positivity)).trans
    (D.distortion p hp q hq).1

/-- The old D collar's arclength point and the actual C turn point
admit the exact model-radius bound, for either branch and including
the shared node. The chart identity and stop are checked inputs. -/
theorem CauchyLensEndpointCollar.point_turn_gap
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z)
    (hhi : 0 < dhi) (hstop : A.stop = C₁ * ρ) (hS : 2 * (C₁ * ρ) ≤ S)
    {s t : ℝ} (hs : s ∈ Icc 0 A.len) (ht : t ∈ Icc (C₁ * ρ) (2 * (C₁ * ρ))) :
    (t - A.curveIndex s) / ((10/9 : ℝ) * dhi) ≤
      ‖D.Z (lensTransition ρ c₁ C₁ A.side t) - A.point s‖ := by
  let p := cauchyAiryLensDirection A.side * (A.curveIndex s : ℂ)
  let q := lensTransition ρ c₁ C₁ A.side t
  have hidx := A.curveIndex_mem hs
  have hi₀ : 0 ≤ A.curveIndex s := A.start_mem.1.trans hidx.1
  have hstop₀ : 0 ≤ C₁ * ρ := hstop ▸ A.stop_mem.1
  have ht₀ : 0 ≤ t := hstop₀.trans ht.1
  have hp : ‖p‖ = A.curveIndex s := by
    dsimp only [p]
    rw [norm_mul, cauchyAiryLensDirection_unit, one_mul, Complex.norm_of_nonneg hi₀]
  have hq : ‖q‖ = t := lensPoint_norm t A.side _ ht₀
  have hM : A.curveIndex s ≤ S := calc
    _ ≤ A.stop := hidx.2
    _ = C₁ * ρ := hstop
    _ ≤ 2 * (C₁ * ρ) := by linarith only [hstop₀]
    _ ≤ S := hS
  have hpD : p ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hp] using hM
  have hqD : q ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hq] using ht.2.trans hS
  have hg := D.model_radius_gap hhi hpD hqD
  have hAP : A.point s = D.Z p := by
    rw [A.point_index]
    change C.Z p = D.Z p
    rw [hZ]
  rw [hp, hq] at hg
  simpa only [hAP] using hg

/-- There is a genuine common physical point at the seam (not only a
zero lower bound in the touching inequality). -/
theorem CauchyLensEndpointCollar.point_turn_join
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = C₁ * ρ) :
    A.point A.len = D.Z (lensTransition ρ c₁ C₁ A.side (C₁ * ρ)) := by
  have hStopPos : 0 < C₁ * ρ := hstop ▸ A.start_pos.trans_le A.regular.ordered
  have hP := A.regular.arclengthParam_endpoints.2
  change A.point A.len = C.Z (cauchyAiryLensDirection A.side * (A.stop : ℂ)) at hP
  rw [hP, hZ, hstop, (lensTransition_left_join ρ c₁ C₁ _ A.side hStopPos le_rfl).1,
    d8AiryModelRay_eq]

/-- Speed bound on any subinterval of an already checked regular arc.
This does not extend its certified parameters. -/
theorem CauchyRegularCurveData.subinterval_length_upper
    {γ v w : ℝ → ℂ} {lo a b hi m M V x y : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    cauchyCurveArclength v x y ≤ V * (y - x) := by
  have E : CauchyRegularCurveData γ v w lo x y hi m M V :=
    ⟨D.left_open.trans_le hx, hxy, hy.trans_lt D.right_open, D.curve_deriv,
      D.velocity_deriv, D.regular, D.speed_pos,
      fun t ht => D.speed_lower t ⟨hx.trans ht.1, ht.2.trans hy⟩,
      fun t ht => D.speed_upper t ⟨hx.trans ht.1, ht.2.trans hy⟩,
      fun t ht => D.acceleration_upper t ⟨hx.trans ht.1, ht.2.trans hy⟩⟩
  exact E.length_bounds.2

/-- The remaining, rather than elapsed, arclength on the straight collar
is bounded by the remaining model radius times its checked speed cap. -/
theorem CauchyLensEndpointCollar.remaining_le_radius
    {C : CauchyLensEndpointChart} {ρ : ℝ}
    (A : CauchyLensEndpointCollar C ρ) {s : ℝ} (hs : s ∈ Icc 0 A.len) :
    A.len - s ≤ (9/8 : ℝ) * ‖C.linear‖ * (A.stop - A.curveIndex s) := by
  let t := A.curveIndex s
  have h := A.curveIndex_mem hs
  have hca : ContinuousOn (fun u => ‖C.velocity A.side u‖) (Icc A.start t) :=
    A.regular.velocity_continuousOn.norm.mono fun _ hu =>
      A.regular.compact_subset ⟨hu.1, hu.2.trans h.2⟩
  have hcb : ContinuousOn (fun u => ‖C.velocity A.side u‖) (Icc t A.stop) :=
    A.regular.velocity_continuousOn.norm.mono fun _ hu =>
      A.regular.compact_subset ⟨h.1.trans hu.1, hu.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hca.intervalIntegrable_of_Icc (μ := volume) h.1)
    (hcb.intervalIntegrable_of_Icc (μ := volume) h.2)
  change cauchyCurveArclength (C.velocity A.side) A.start t +
    cauchyCurveArclength (C.velocity A.side) t A.stop = A.len at hadd
  have hinv := A.regular.arclength_inverse hs
  change cauchyCurveArclength (C.velocity A.side) A.start t = s at hinv
  rw [hinv] at hadd
  rw [← hadd, add_sub_cancel_left]
  exact A.regular.subinterval_length_upper h.1 h.2 le_rfl

/-- The checked regular turn can now be passed to the existing touching
operator adapter in true arclength. The source endpoint distance is
A.len-s (reverse the old collar parameter), and the turn starts at
zero. An arbitrary shared positive upper speed bound is allowed. -/
theorem CauchyLensEndpointCollar.point_turn_arclength_touching_gap
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z)
    (hhi : 0 < dhi) (hstop : A.stop = C₁ * ρ) (hS : 2 * (C₁ * ρ) ≤ S)
    {v acc : ℝ → ℂ} {lo hi m M V : ℝ} (hV : 0 < V)
    (hVC : (9/8 : ℝ) * ‖C.linear‖ ≤ V)
    (T : CauchyRegularCurveData (fun u => D.Z (lensTransition ρ c₁ C₁ A.side u))
      v acc lo (C₁ * ρ) (2 * (C₁ * ρ)) hi m M V)
    {s t : ℝ} (hs : s ∈ Icc 0 A.len)
    (ht : t ∈ Icc 0 (cauchyCurveArclength v (C₁ * ρ) (2 * (C₁ * ρ)))) :
    ((A.len - s) + t) / (((10/9 : ℝ) * dhi) * V) ≤
      ‖cauchyCurveArclengthParam (fun u => D.Z (lensTransition ρ c₁ C₁ A.side u))
        v (C₁ * ρ) lo hi t - A.point s‖ := by
  let u := cauchyCurveArclengthInv v (C₁ * ρ) lo hi t
  have hu : u ∈ Icc (C₁ * ρ) (2 * (C₁ * ρ)) := T.inverse_mem ht
  have hbase := A.point_turn_gap (c₁ := c₁) D hZ hhi hstop hS hs hu
  have hleft := (A.remaining_le_radius hs).trans
    (mul_le_mul_of_nonneg_right hVC (sub_nonneg.mpr (A.curveIndex_mem hs).2))
  have hright : t ≤ V * (u - C₁ * ρ) := by
    have hinv := T.arclength_inverse ht
    change cauchyCurveArclength v (C₁ * ρ) u = t at hinv
    rw [← hinv]
    exact T.subinterval_length_upper le_rfl hu.1 hu.2
  have hsum : A.len - s + t ≤ V * (u - A.curveIndex s) := calc
    _ ≤ V * (A.stop - A.curveIndex s) + V * (u - C₁ * ρ) :=
      add_le_add hleft hright
    _ = _ := by rw [hstop]; ring
  have hU : 0 < (10/9 : ℝ) * dhi := by positivity
  calc
    _ = ((A.len - s + t) / V) / ((10/9 : ℝ) * dhi) := by
      rw [div_div, mul_comm V]
    _ ≤ (u - A.curveIndex s) / ((10/9 : ℝ) * dhi) :=
      div_le_div_of_nonneg_right ((div_le_iff₀ hV).2 (by simpa only [mul_comm] using hsum)) hU.le
    _ ≤ _ := hbase

end
end Nuttall.DeficitI

