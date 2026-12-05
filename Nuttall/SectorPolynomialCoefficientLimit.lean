import Nuttall.SectorAnalyticCoefficientLimit
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace Nuttall

open Filter Set
open scoped Topology BigOperators

private noncomputable def polynomialScalarSeries (P : Polynomial ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ P.coeff

private theorem polynomialScalarSeries_radius (P : Polynomial ℂ) :
    (polynomialScalarSeries P).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  refine (hasSum_sum_of_ne_finset_zero (s:=Finset.range (P.natDegree+1))
    (f:=fun k => ‖polynomialScalarSeries P k‖*(r:ℝ)^k) ?_).summable
  intro k hk
  have H := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))
  simp [polynomialScalarSeries,FormalMultilinearSeries.ofScalars_norm,
    Polynomial.coeff_eq_zero_of_natDegree_lt H]

private theorem polynomialScalarSeries_sum (P : Polynomial ℂ) :
    (polynomialScalarSeries P).sum = P.eval := by
  funext z
  change FormalMultilinearSeries.ofScalarsSum P.coeff z = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq,Polynomial.eval_eq_sum_range]
  apply HasSum.tsum_eq
  simp_rw [smul_eq_mul]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  have H := Nat.lt_of_succ_le (Nat.le_of_not_gt (fun h => hk (Finset.mem_range.mpr h)))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt H,zero_mul]

/-- Holomorphic limits of polynomials converge coefficientwise to the
specified scalar series at the origin. No product identity is assumed
by the proof beyond the supplied locally uniform convergence. -/
theorem tendsto_polynomial_coeff_of_locallyUniformlyOn
    {ι : Type*} {l : Filter ι} {U : Set ℂ} {P : ι → Polynomial ℂ}
    {f : ℂ → ℂ} {a : ℕ → ℂ} (hU : IsOpen U) (hz : 0 ∈ U)
    (h : TendstoLocallyUniformlyOn (fun i => (P i).eval) f l U)
    (ha : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0) (j : ℕ) :
    Tendsto (fun i => (P i).coeff j) l (𝓝 (a j)) := by
  have hP (i : ι) : AnalyticOnNhd ℂ (P i).eval U := by
    have H := (polynomialScalarSeries (P i)).analyticOnNhd
    rw [polynomialScalarSeries_sum,polynomialScalarSeries_radius,Metric.eball_top] at H
    exact H.mono (subset_univ _)
  have hA (i : ι) :
      HasFPowerSeriesAt (P i).eval (FormalMultilinearSeries.ofScalars ℂ (P i).coeff) 0 := by
    have hp : 0<(polynomialScalarSeries (P i)).radius := by
      rw [polynomialScalarSeries_radius]
      exact ENNReal.zero_lt_top
    have H := ((polynomialScalarSeries (P i)).hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
    rw [polynomialScalarSeries_sum] at H
    exact H
  exact tendsto_complex_series_coeff_of_locallyUniformlyOn hU hz hP h hA ha j

#print axioms tendsto_polynomial_coeff_of_locallyUniformlyOn

end Nuttall
