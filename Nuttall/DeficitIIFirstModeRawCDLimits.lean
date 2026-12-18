import Nuttall.DeficitIIFirstModeRawCDDiskCorrection
import Nuttall.DeficitIIFirstModeRawCDInfinityCalibration
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Set Filter Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix Topology
noncomputable section

/-- The diagonal gauge is nonzero, so the C85 limit itself supplies
the exact raw row limits and C95 calibration.  No additional existence
hypothesis for the raw limits and no nontriviality of the filter are
needed to define these canonical constants. -/
theorem c108_raw_limits_from_stopped_matrix
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional) (F : Filter ℂ)
    (hH : Tendsto (c85StoppedCDMatrix stop q n S χ ℓ) F
      (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℂ))) :
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := fun i => cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let raw := fun i w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    let Hinf : Fin 2 → D8Row :=
      fun i => WithLp.toLp 2 (fun j => (l i)⁻¹*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
    (∀ i, Tendsto (raw i) F (𝓝 (Hinf i))) ∧
    (∀ i j, l i*(Hinf i).ofLp j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) ∧
    (∀ i, ‖l i‖*‖Hinf i‖ = 1) := by
  intro lam ell l raw Hinf
  have hn (i : Fin 2) : l i ≠ 0 := by
    dsimp [l,cdTempoLeftGauge]
    rw [Matrix.diagonal_apply_eq]
    split <;> exact Complex.exp_ne_zero _
  have hCal (i j : Fin 2) :
      l i*(Hinf i).ofLp j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    change l i*((l i)⁻¹*(1 : Matrix (Fin 2) (Fin 2) ℂ) i j) = _
    rw [←mul_assoc,mul_inv_cancel₀ (hn i),one_mul]
  refine ⟨?_,hCal,fun i => c95_left_calibration_cancels_row_norm (l i) (Hinf i) i (hCal i)⟩
  intro i
  let R (X : Matrix (Fin 2) (Fin 2) ℂ) : D8Row :=
    WithLp.toLp 2 (fun j => (l i)⁻¹*X i j)
  have hPi : Continuous (fun (X : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) =>
      (l i)⁻¹*X i j) :=
    continuous_pi (fun j => continuous_const.mul
      ((continuous_apply j).comp (continuous_apply i)))
  have hLp : Continuous (WithLp.toLp 2 : (Fin 2 → ℂ) → D8Row) := PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)
  have hc : Continuous R := Continuous.comp hLp hPi
  have hEq : (fun w => R (c85StoppedCDMatrix stop q n S χ ℓ w)) = raw i := by
    funext w
    apply WithLp.ofLp_injective
    funext j
    change (l i)⁻¹*(l i*(raw i w).ofLp j) = (raw i w).ofLp j
    rw [←mul_assoc,inv_mul_cancel₀ (hn i),one_mul]
  have hR : Tendsto (fun w => R (c85StoppedCDMatrix stop q n S χ ℓ w)) F (𝓝 (Hinf i)) :=
    hc.continuousAt.tendsto.comp hH
  rwa [hEq] at hR

end
end Nuttall.DeficitII
