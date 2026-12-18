import Nuttall.DeficitIINegativeWitnessBridge
import Nuttall.DeficitIIReciprocalBounds
import Nuttall.DeficitIComplexWindowActualStoppedAssemblySecondOrder

/-! Tempo.tex (2), conditional on the explicit Part II witness.
The Part I lower bound is the actual second-order terminal theorem. -/

namespace Nuttall.DeficitII

open Filter
open scoped Topology

/-- Positivity of the actual deficit and the two-sided
reciprocal error. -/
theorem eventually_tempo_reciprocal_error_le
    (hWitness : ∀ t₀ : ℝ, 0 < t₀ →
      TempoNegativeHankelWitness t₀)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop,
      0 < tempoActualDeficit r ∧
      |2*(r : ℝ)/tempoActualDeficit r-
        (tempoL (r : ℝ)+1)| ≤ η := by

  have hUpper :=
    eventually_tempo_upper_with_guard hWitness η hη

  have hLower :=
    Nuttall.DeficitI.eventually_deficit_second_order_of_actual_stopped_geometry
      η hη

  filter_upwards [
    hUpper,hLower,eventually_gt_atTop (0 : ℕ)]
    with r hU hL hr

  have hrR : 0 < (r : ℝ) := by
    exact_mod_cast hr

  have hplus : 0 < tempoL (r : ℝ)+1+η := by
    linarith only [hU.1,hη]

  have hden :
      Real.log (r : ℝ)-
        Real.log (Real.log (r : ℝ))+1-
        Real.log Real.pi+η =
      tempoL (r : ℝ)+1+η := by
    unfold tempoL
      Nuttall.DeficitI.secondOrderWindowDenom
    ring

  rw [hden] at hL

  exact reciprocal_deficit_error_le
    hrR hU.1 hplus
    (show
      2*(r : ℝ)/(tempoL (r : ℝ)+1+η) ≤
        tempoActualDeficit r from hL)
    hU.2.le

/-- The precise residual in (2) tends to zero,
not just its leading ratio. -/
theorem tendsto_tempo_reciprocal_deficit_error_of_negative_witness
    (hWitness : ∀ t₀ : ℝ, 0 < t₀ →
      TempoNegativeHankelWitness t₀) :
    Tendsto (fun r : ℕ =>
      2*(r : ℝ)/tempoActualDeficit r-
        (tempoL (r : ℝ)+1)) atTop (𝓝 0) := by

  apply Metric.tendsto_nhds.2
  intro ε hε

  filter_upwards [
    eventually_tempo_reciprocal_error_le
      hWitness (ε/2) (half_pos hε)]
    with r H

  rw [Real.dist_eq, sub_zero]
  exact H.2.trans_lt (half_lt_self hε)

end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.eventually_tempo_reciprocal_error_le
#print axioms Nuttall.DeficitII.tendsto_tempo_reciprocal_deficit_error_of_negative_witness
