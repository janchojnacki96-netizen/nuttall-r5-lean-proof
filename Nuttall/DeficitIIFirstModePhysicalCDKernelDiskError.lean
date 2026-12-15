import Nuttall.DeficitIIFirstModeNormalizedCDColumnError
import Nuttall.DeficitIIFirstModeCDKernelDiskError

namespace Nuttall.DeficitII
open Complex Metric Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Simultaneous comparison of all four actual calibrated CD entries.
The source-free disk and bounds concern the same stopped matrix, model
and physical nodes, which also supplies diagonal derivatives. -/
theorem c92_actual_cd_kernel_error_from_stopped_disks
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) (z : Fin 2 → ℂ)
    {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hgap : ∀ i j, i ≠ j → 1 ≤ ‖z j-z i‖) :
    let H := c85StoppedCDMatrix stop q n S χ ℓ
    let N := firstModeOuterValueB16 S.a S.b (4*(q:ℝ)*e) χ
    let ell := calibratedMellinLevel S.a S.u S.h S.R (((n+1:ℕ):ℝ)/(q:ℝ)) e
    let s := tempoPhaseScalar q
      (c18LiteralG S.a S.b S.u S.h S.R (((n+1:ℕ):ℝ)/(q:ℝ)) e χ) ell
    let Y := cdGaugeY ℓ n (cdTempoLeftGauge ((q:ℂ)*ell/2)) s
    let Ncol := fun w i => N w i 0
    let η := 2*δ*C
    let W := C+η
    (∀ i w, w ∈ closedBall (z i) r →
      (∀ tip, (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖) ∧
      d8ActualStoppedOuterLensLabel stop.E stop.Q (e^8) stop.F χ w = none ∧
      (∀ k j, ‖(H w-1) k j‖ ≤ δ) ∧ (∀ k, ‖Ncol w k‖ ≤ C)) →
    (∀ i k, DiffContOnCl ℂ (fun w => Y w k) (ball (z i) r)) →
    (∀ i k, DiffContOnCl ℂ (fun w => Ncol w k) (ball (z i) r)) →
    ∀ i j, ‖cdColumnKernel Y (z i) (z j) - cdColumnKernel Ncol (z i) (z j)‖ ≤
      4*(max W (W/r))*(max η (η/r)) := by
  intro H N ell s Y Ncol η W hDisk hY hN
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hW : 0 ≤ W := add_nonneg hC hη
  have hcol (i : Fin 2) (w : ℂ) (hw : w∈closedBall (z i) r) (k : Fin 2) :
      ‖Y w k‖ ≤ W ∧ ‖Ncol w k‖ ≤ W ∧ ‖Y w k-Ncol w k‖ ≤ η := by
    obtain ⟨hρ,hL,hH,hNw⟩ := hDisk i w hw
    have hc : ‖Y w k-Ncol w k‖ ≤ η :=
      c90_actual_normalized_cd_column_error stop q n S χ ℓ w hδ hC hρ hL hH hNw k
    have hy : ‖Y w k‖ ≤ W := by
      calc
        ‖Y w k‖ = ‖(Y w k-Ncol w k)+Ncol w k‖ := by rw [sub_add_cancel]
        _ ≤ ‖Y w k-Ncol w k‖ + ‖Ncol w k‖ := norm_add_le _ _
        _ ≤ W := (add_le_add hc (hNw k)).trans_eq (add_comm _ _)
    exact ⟨hy,(hNw k).trans (le_add_of_nonneg_right hη),hc⟩
  exact c91_cd_kernel_error_of_two_disks z Y Ncol hr hW hη hgap hY hN
    (fun i k => hcol i _ (mem_closedBall_self hr.le) k)
    (fun i k w hw => hcol i w (sphere_subset_closedBall hw) k)

end
end Nuttall.DeficitII
