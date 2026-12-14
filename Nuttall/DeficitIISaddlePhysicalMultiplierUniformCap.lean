import Nuttall.DeficitIISaddleVerticalErrorFromEndpoints
import Nuttall.DeficitIINearRingHessian

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- A common bounded multiplier disk from the joint Lipschitz certificate,
with no control assumed for the literal continued action on that disk. -/
theorem d83_physical_multiplier_uniform_cap
    {e lam ρ r₀ L : ℝ} (S : TempoA16Saddle e lam)
    (hL : 0 ≤ L) (hr : r₀ ≤ ρ)
    (hLip : ∀ x ∈ ball tempoJointBase ρ, ∀ y ∈ ball tempoJointBase ρ,
      ‖tempoJointH x-tempoJointH y‖ ≤ L*dist x y)
    (hPoint : (c18Params S.a S.b S.u S.h S.R e, (0:ℂ)) ∈ ball tempoJointBase ρ)
    (hCenter : ‖tempoSaddleH S.a S.b S.u S.h S.R e 0‖ ≤ 2)
    (v : ℂ) (hv : v ∈ ball (0:ℂ) r₀) :
    ‖tempoSaddleH S.a S.b S.u S.h S.R e v‖ ≤ 2+L*r₀ := by
  let P := c18Params S.a S.b S.u S.h S.R e
  let H := tempoSaddleH S.a S.b S.u S.h S.R e
  have hP : dist P tempoJointBase.1 < ρ := by
    have h : dist (P,(0:ℂ)) tempoJointBase < ρ := mem_ball.mp hPoint
    rw [Prod.dist_eq] at h
    exact (le_max_left _ _).trans_lt h
  have hv' : ‖v‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hv
  have hV : (P,v) ∈ ball tempoJointBase ρ := by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt hP ?_
    change dist v (0:ℂ) < ρ
    rw [dist_zero_right]
    exact hv'.trans_le hr
  have hc : dist (P,v) (P,(0:ℂ)) = ‖v‖ := by
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
  have hLiteral (t : ℂ) : tempoJointH (P,t) = H t :=
    tempoJointH_literal S.a S.b S.u S.h S.R e t
  have hDiff := hLip (P,v) hV (P,0) hPoint
  rw [hc, hLiteral, hLiteral] at hDiff
  have hA := norm_add_le (H v-H 0) (H 0)
  rw [sub_add_cancel] at hA
  calc
    ‖H v‖ ≤ ‖H v-H 0‖+‖H 0‖ := hA
    _ ≤ L*‖v‖+2 := add_le_add hDiff hCenter
    _ ≤ 2+L*r₀ := by
      have hh := mul_le_mul_of_nonneg_left hv'.le hL
      linarith

end
end Nuttall.DeficitII
