import Nuttall.DeficitIIInhomogeneousPointCorrection
import Nuttall.DeficitICauchyNativeRowSmallNorm
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex MeasureTheory Set Nuttall.DeficitI
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section

/-- A disk of half the measured source clearance costs at most a
factor two in the actual native test norm. Orientations are retained. -/
theorem c93_native_point_test_norm_on_half_gap
    (A : CauchyAnalyticSource) (σ c w : ℂ) {r : ℝ} (hr : 0 < r)
    (hc : c ∉ A.closedSource) (hw : w ∉ A.closedSource)
    (hgap : ∀ t ∈ A.support, 2*r ≤ ‖A.point t-c‖)
    (hNear : ‖w-c‖ ≤ r) :
    ‖c56PointTest A σ w hw‖ ≤ 2*‖c56PointTest A σ c hc‖ := by
  apply MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(c56_test_memLp A σ w hw).coeFn_toLp,
    (c56_test_memLp A σ c hc).coeFn_toLp] with t ht hu
  change c56PointTest A σ w hw t = c56TestFunction A σ w t at ht
  change c56PointTest A σ c hc t = c56TestFunction A σ c t at hu
  rw [ht,hu]
  by_cases hs : t ∈ A.support
  · have htr : ‖A.point t-c‖ ≤ ‖A.point t-w‖+‖w-c‖ := by
      rw [show A.point t-c = (A.point t-w)+(w-c) by ring]
      exact norm_add_le _ _
    have hpos : 0 < ‖A.point t-c‖ := (by positivity : 0 < 2*r).trans_le (hgap t hs)
    have hHalf : ‖A.point t-c‖/2 ≤ ‖A.point t-w‖ := by
      linarith only [htr,hgap t hs,hNear]
    have hn : ‖A.tangent t‖ / ‖A.point t-w‖ ≤ 2*(‖A.tangent t‖/‖A.point t-c‖) := by
      calc
        _ ≤ ‖A.tangent t‖ / (‖A.point t-c‖/2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hHalf
        _ = _ := by ring
    simp only [c56TestFunction,Set.indicator_of_mem hs,Complex.norm_conj,norm_mul,norm_div]
    calc
      _ ≤ ‖cauchyArcCauchyScale σ‖*(2*(‖A.tangent t‖/‖A.point t-c‖)) :=
        mul_le_mul_of_nonneg_left hn (norm_nonneg _)
      _ = _ := by ring
  · simp [c56TestFunction,hs]

/-- Summing the original components incurs no cardinality factor. -/
theorem c93_native_contour_test_norm_on_half_gap
    {ι : Type*} [Fintype ι] (A : ι → CauchyAnalyticSource)
    (σ : ι → ℂ) (c w : ℂ) {r : ℝ} (hr : 0 < r)
    (hc : ∀ i, c ∉ (A i).closedSource) (hw : ∀ i, w ∉ (A i).closedSource)
    (hgap : ∀ i t, t ∈ (A i).support → 2*r ≤ ‖(A i).point t-c‖)
    (hNear : ‖w-c‖ ≤ r) :
    ‖c56ContourTest A σ w hw‖ ≤ 2*‖c56ContourTest A σ c hc‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,cauchyContourL2_norm_sq,cauchyContourL2_norm_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    (c93_native_point_test_norm_on_half_gap (A i) (σ i) c w hr (hc i) (hw i) (hgap i) hNear)

end
end Nuttall.DeficitII
