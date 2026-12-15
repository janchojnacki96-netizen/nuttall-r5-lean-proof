import Nuttall.DeficitIIFirstModeStoppedCDDiskCorrection
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Metric Set MeasureTheory Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix BigOperators
noncomputable section

/-- Left calibration of an actual raw row does not cost a large
exponential in a *relative* forcing budget. -/
theorem c95_left_calibration_cancels_row_norm
    (l : ℂ) (V : D8Row) (i : Fin 2)
    (h : ∀ j, l * V.ofLp j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) :
    ‖l‖*‖V‖ = 1 := by
  let W : D8Row := WithLp.toLp 2 (fun j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have he : l • V = W := by
    apply WithLp.ofLp_injective
    funext j
    exact h j
  have hn : ‖W‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    fin_cases i <;> norm_num [W,Matrix.one_apply]
  rw [← norm_smul,he,hn]

set_option maxHeartbeats 3200000 in
/-- Derive the stopped-disk entry bounds from *raw* two-row
representations. Their individual left gauges cancel against the
relative forcing bounds, retaining the exact calibrated CD matrix. -/
theorem c95_stopped_cd_entries_from_raw_row_bounds
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional)
    {ι : Type*} [Fintype ι] (A : ι → CauchyAnalyticSource) (σ : ι → ℂ)
    (c : ℂ) {r T F : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (g g₀ : Fin 2 → D8TraceRows ι (Fin 2)) (Hinf : Fin 2 → D8Row)
    (hgap : ∀ i t, t ∈ (A i).support → 2*r ≤ ‖(A i).point t-c‖)
    (hc : ∀ i, c ∉ (A i).closedSource)
    (hTest : ‖c56ContourTest A σ c hc‖ ≤ T)
    (hg : ∀ i, ‖g i‖ ≤ 2*‖g₀ i‖)
    (hForce : ∀ i, ‖g₀ i‖ ≤ F*‖Hinf i‖) :
    let lam := ((n+1:ℕ):ℝ)/(q:ℝ)
    let ell := calibratedMellinLevel S.a S.u S.h S.R lam e
    let l := fun i => cdTempoLeftGauge ((q:ℂ)*ell/2) i i
    let raw := fun i w => firstModeStoppedH stop q (n+2) S.a S.b S.u S.h S.R
      lam (4*(q:ℝ)*e) e (e^8) χ (c81CDCoeff ℓ n i) ell w
    (∀ i j, l i*(Hinf i).ofLp j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) →
    (∀ w ∈ closedBall c r, ∀ i k, (raw i w).ofLp k-(Hinf i).ofLp k =
      ∑ j, (A j).apply (σ j) ((d8TraceRowCoordinate (g i) k).ofLp j) w) →
    ∀ w ∈ closedBall c r, ∀ i k,
      ‖(c85StoppedCDMatrix stop q n S χ ℓ w-1) i k‖ ≤ 4*T*F := by
  intro lam ell l raw hNorm hRep w hw i k
  have hNear : ‖w-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hOff (j : ι) : w ∉ (A j).closedSource :=
    c94_off_native_closed_source_on_half_gap (A j) c w hr (hgap j) hNear
  have hDiskTest : ‖c56ContourTest A σ w hOff‖ ≤ 2*T :=
    (c93_native_contour_test_norm_on_half_gap A σ c w hr hc hOff hgap hNear).trans
      (mul_le_mul_of_nonneg_left hTest (by norm_num))
  have hb := c56_actual_point_correction A σ (raw i) (Hinf i) (g i) (g₀ i) w hOff
    (hg i) (hRep w hw i) k
  have hs : ‖l i‖*‖Hinf i‖=1 := c95_left_calibration_cancels_row_norm (l i) (Hinf i) i (hNorm i)
  change ‖l i*(raw i w).ofLp k-(1 : Matrix (Fin 2) (Fin 2) ℂ) i k‖ ≤ _
  rw [← hNorm i k, ← mul_sub, norm_mul]
  calc
    _ ≤ ‖l i‖*(2*‖c56ContourTest A σ w hOff‖*‖g₀ i‖) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖l i‖*((2*(2*T))*(F*‖Hinf i‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hDiskTest (by norm_num))
          (hForce i) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by calc
      _ = (4*T*F)*(‖l i‖*‖Hinf i‖) := by ring
      _ = _ := by rw [hs,mul_one]

end
end Nuttall.DeficitII
