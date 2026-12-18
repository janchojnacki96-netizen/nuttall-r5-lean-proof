import Nuttall.DeficitIIFirstModeNativeTestDiskBudget
import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity

namespace Nuttall.DeficitII
open Complex Metric Set MeasureTheory Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Matrix BigOperators
noncomputable section

/-- A uniform gap on the literal source extends to its closure. -/
theorem c94_off_native_closed_source_on_half_gap
    (A : CauchyAnalyticSource) (c w : ℂ) {r : ℝ} (hr : 0 < r)
    (hgap : ∀ t ∈ A.support, 2*r ≤ ‖A.point t-c‖)
    (hNear : ‖w-c‖ ≤ r) :
    w ∉ A.closedSource := by
  have hc : IsClosed {z : ℂ | 2*r ≤ ‖z-c‖} :=
    isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hs : A.point '' A.support ⊆ {z : ℂ | 2*r ≤ ‖z-c‖} := by
    rintro _ ⟨t,ht,rfl⟩
    exact hgap t ht
  intro hw
  have hg : 2*r ≤ ‖w-c‖ := (closure_minimal hs hc) hw
  linarith only [hNear,hg,hr]

set_option maxHeartbeats 3200000 in
/-- Feed the C92 stopped-matrix entry estimate directly from the
inhomogeneous Cauchy representation, using the *center* test norm
and the actual clearance. No kernel estimates are assumed. -/
theorem c94_stopped_cd_entries_on_half_gap
    (stop : D10ActualStoppedContour) (q n : ℕ) {e : ℝ}
    (S : TempoA16Saddle e (((n+1:ℕ):ℝ)/(q:ℝ)))
    (χ : ℝ → ℝ) (ℓ : CDFunctional)
    {ι : Type*} [Fintype ι] (A : ι → CauchyAnalyticSource) (σ : ι → ℂ)
    (c : ℂ) {r T F : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (g g₀ : Fin 2 → D8TraceRows ι (Fin 2))
    (hgap : ∀ i t, t ∈ (A i).support → 2*r ≤ ‖(A i).point t-c‖)
    (hc : ∀ i, c ∉ (A i).closedSource)
    (hTest : ‖c56ContourTest A σ c hc‖ ≤ T)
    (hg : ∀ i, ‖g i‖ ≤ 2*‖g₀ i‖)
    (hForce : ∀ i, ‖g₀ i‖ ≤ F) :
    let H := c85StoppedCDMatrix stop q n S χ ℓ
    (∀ w ∈ closedBall c r, ∀ i k,
        (H w-1) i k = ∑ j, (A j).apply (σ j) ((d8TraceRowCoordinate (g i) k).ofLp j) w) →
    ∀ w ∈ closedBall c r, ∀ i k, ‖(H w-1) i k‖ ≤ 4*T*F := by
  intro H hRep w hw i k
  have hNear : ‖w-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hw
  have hOff (j : ι) : w ∉ (A j).closedSource :=
    c94_off_native_closed_source_on_half_gap (A j) c w hr (hgap j) hNear
  have hDiskTest : ‖c56ContourTest A σ w hOff‖ ≤ 2*T :=
    (c93_native_contour_test_norm_on_half_gap A σ c w hr hc hOff hgap hNear).trans
      (mul_le_mul_of_nonneg_left hTest (by norm_num))
  let Y : D8Row := WithLp.toLp 2 (fun j => H w i j)
  let Y₀ : D8Row := WithLp.toLp 2 (fun j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hRow (j : Fin 2) :
      Y.ofLp j-Y₀.ofLp j = ∑ a, (A a).apply (σ a)
        ((d8TraceRowCoordinate (g i) j).ofLp a) w := by
    simpa [Y,Y₀,Matrix.sub_apply] using hRep w hw i j
  have hb := c56_actual_point_correction A σ (fun _ => Y) Y₀ (g i) (g₀ i) w hOff (hg i) hRow k
  calc
    ‖(H w-1) i k‖ ≤ 2*‖c56ContourTest A σ w hOff‖*‖g₀ i‖ := by
      simpa [Y,Y₀,Matrix.sub_apply] using hb
    _ ≤ (2*(2*T))*F := mul_le_mul
      (mul_le_mul_of_nonneg_left hDiskTest (by norm_num)) (hForce i) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end Nuttall.DeficitII
