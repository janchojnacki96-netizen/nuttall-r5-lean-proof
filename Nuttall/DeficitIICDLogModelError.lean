import Nuttall.DeficitIIStoppedDiskKernelErrorBudget
import Nuttall.DeficitIICDOuterSzegoRelativeError

namespace Nuttall.DeficitII
open Complex Metric Set Nuttall.DeficitI TruncatedDeformation OuterModel CurvedQuarterRoot
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 4200000 in
/-- Uniform error in the four normalized physical CD entries
against the log model. The disk-radius loss applies only to
the stopped-matrix correction, not the exact Szegő scalar. -/
theorem c207_actual_cd_log_model_error
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) (z : Fin 2 → ℂ)
    {r δ C P η : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδP : δ ≤ P/(q:ℝ))
    (hC : 0 ≤ C) (hCP : C ≤ P) (hP : 1 ≤ P) (hrP : r⁻¹ ≤ P)
    (hη : η+η ≤ 1)
    (hgap : ∀ i j, i ≠ j → 1 ≤ ‖z j-z i‖) :
    let d := 4*(q:ℝ)*e
    let a := S.a
    let b := S.b
    let H := c85StoppedCDMatrix stop q n S χ ℓ
    let N := fun v i => firstModeOuterValueB16 a b d χ v i 0
    let ell := calibratedMellinLevel a S.u S.h S.R (((n+1:ℕ):ℝ)/(q:ℝ)) e
    let s := tempoPhaseScalar q
      (c18LiteralG a b S.u S.h S.R (((n+1:ℕ):ℝ)/(q:ℝ)) e χ) ell
    let Y := cdGaugeY ℓ n (cdTempoLeftGauge ((q:ℂ)*ell/2)) s
    let g₀ := fun v : ℂ => (7/4:ℂ)*Complex.log v
    let E := szegoExponent a b χ (deriv χ) (firstModeLog d)
    let E₀ := szegoExponent a b χ (deriv χ) g₀
    let N₀ := fun v i => outerModel (szegoInfinity a b χ (deriv χ) g₀)
      (curvedGamma a b χ v) (exp (E₀ v)) i 0
    (∀ i w, w ∈ closedBall (z i) r →
      (∀ tip, (stop.E tip).ρ ≤ ‖w-(stop.E tip).chart.tip‖) ∧
      d8ActualStoppedOuterLensLabel stop.E stop.Q (e^8) stop.F χ w = none ∧
      (∀ k j, ‖(H w-1) k j‖ ≤ δ) ∧ (∀ k, ‖N w k‖ ≤ C)) →
    (∀ i k, DiffContOnCl ℂ (fun w => Y w k) (ball (z i) r)) →
    (∀ i k, DiffContOnCl ℂ (fun w => N w k) (ball (z i) r)) →
    (∀ i, DifferentiableAt ℂ E (z i) ∧ DifferentiableAt ℂ E₀ (z i)) →
    (∀ i k : Fin 2, DifferentiableAt ℂ (fun v => outer0 (curvedGamma a b χ v) k 0) (z i)) →
    (∀ i, ‖E (z i)-E₀ (z i)‖ ≤ η) →
    ∀ i j, ‖cdColumnKernel Y (z i) (z j)-cdColumnKernel N₀ (z i) (z j)‖ ≤
      24*P^5/(q:ℝ)+2*(η+η)*‖cdColumnKernel N₀ (z i) (z j)‖ := by
  intro d a b H N ell s Y g₀ E E₀ N₀ hDisk hY hN hE hCore hLog i j
  have hM := c92_actual_cd_kernel_error_from_stopped_disks stop q n S χ ℓ z
    hr hδ hC hgap hDisk hY hN i j
  have hM' : ‖cdColumnKernel Y (z i) (z j)-cdColumnKernel N (z i) (z j)‖ ≤ 24*P^5/(q:ℝ) :=
    hM.trans (c201_stopped_disk_kernel_error_budget (by exact_mod_cast hq) hr
      hP hC hCP hδ hδ1 hδP hrP)
  have hRel : ‖cdColumnKernel N (z i) (z j)-cdColumnKernel N₀ (z i) (z j)‖ ≤
      2*(η+η)*‖cdColumnKernel N₀ (z i) (z j)‖ :=
    c206_literal_outer_kernel_relative_error a b d χ (z i) (z j)
      (fun _ => hE i) (fun _ => hCore i) (hLog i) (hLog j) hη
  rw [show cdColumnKernel Y (z i) (z j)-cdColumnKernel N₀ (z i) (z j) =
    (cdColumnKernel Y (z i) (z j)-cdColumnKernel N (z i) (z j))+
    (cdColumnKernel N (z i) (z j)-cdColumnKernel N₀ (z i) (z j)) by ring]
  exact (norm_add_le _ _).trans (add_le_add hM' hRel)

end
end Nuttall.DeficitII
