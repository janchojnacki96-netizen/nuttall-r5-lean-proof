import Nuttall.DeficitILensCommonCollarPhysicalAiryLower

namespace Nuttall.DeficitI.LensCommonCollar
open Complex Metric Set

/-- On one actual physical tip disk, the normalized Airy coordinate
has the same fixed lower spatial scale and a fixed compact upper cap. -/
theorem Chart.physical_airy_norm_two_sided_small_tip_ball
    {Q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}
    (D : Chart Q A F FPrime FSecond Z ZPrime σ) (hR : 0 < Q.R)
    (q : ℕ) (hq : 0 < q) :
    let scale := Real.rpow (q:ℝ) (2/3:ℝ)
    ∃ r > 0, ∀ w ∈ ball A r,
      (scale/Q.V)*‖w-A‖ ≤ ‖(scale:ℂ)*F w‖ ∧ ‖(scale:ℂ)*F w‖ ≤ scale*Q.S := by
  intro scale
  have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hA : A ∈ closedBall A Q.R := mem_closedBall_self hR.le
  have hFA : F A = 0 := by
    have h := D.right 0 (mem_closedBall_self hS.le)
    rwa [D.zero] at h
  have hF : ContinuousAt F A := (D.forward A hA).1.continuousAt
  obtain ⟨r,hr,hNear⟩ := Metric.continuousAt_iff.mp hF Q.S hS
  refine ⟨min r Q.R,lt_min hr hR,?_⟩
  intro w hw
  have hwr := Metric.mem_ball.mp hw
  have hFR : dist (F w) (F A) < Q.S := hNear
    (lt_of_lt_of_le hwr (min_le_left _ _))
  rw [hFA,dist_zero_right] at hFR
  have hFw : F w ∈ closedBall (0:ℂ) Q.S :=
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hFR.le)
  have hwR : w ∈ closedBall A Q.R := Metric.mem_closedBall.mpr
    (hwr.le.trans (min_le_right _ _))
  refine ⟨D.physical_airy_norm_lower hwR hFw q hq,?_⟩
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hscale : 0 ≤ scale := (Real.rpow_pos_of_pos hq' _).le
  rw [Complex.norm_mul,Complex.norm_of_nonneg hscale]
  exact mul_le_mul_of_nonneg_left hFR.le hscale

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.physical_airy_norm_two_sided_small_tip_ball
