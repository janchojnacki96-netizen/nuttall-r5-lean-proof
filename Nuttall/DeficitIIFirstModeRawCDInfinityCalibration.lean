import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- The actual raw far-field rows have the exact C95 calibration:
uniqueness is applied on the same nontrivial exterior filter as the
calibrated matrix limit, not on unrelated subsequences. -/
theorem c96_raw_infty_calibration_from_stopped_limit
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional)
    (F : Filter ℂ) [F.NeBot] (Hinf : Fin 2 → D8Row)
    (hH : Tendsto (c85StoppedCDMatrix stop q n S χ ℓ) F
      (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ))) :
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := fun i => cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let raw := fun i w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    (∀ i, Tendsto (raw i) F (𝓝 (Hinf i))) →
    ∀ i j, l i*(Hinf i).ofLp j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  intro lam ell l raw hRaw i j
  have hC : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ => X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hEntry : Tendsto (fun w => l i*(raw i w).ofLp j) F
      (𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)) :=
    hC.continuousAt.tendsto.comp hH
  have hRawEntry := ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℂ) j).continuousAt.tendsto).comp (hRaw i)
  have hCal : Tendsto (fun w => l i*(raw i w).ofLp j) F
      (𝓝 (l i*(Hinf i).ofLp j)) := tendsto_const_nhds.mul hRawEntry
  exact tendsto_nhds_unique hCal hEntry

end
end Nuttall.DeficitII
