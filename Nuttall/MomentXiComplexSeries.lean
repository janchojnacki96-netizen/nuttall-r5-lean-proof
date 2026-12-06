import Nuttall.MomentXiComplexSeriesSummable
import Nuttall.MomentXiRegularizedSymmetry
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace Nuttall

open Complex Filter Set
open scoped Topology

/-- View the even series as a power series in the square of the argument. -/
noncomputable def xiIntegralSquaredSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun j => (xiIntegralEvenCoeff j : ℂ))

theorem xiIntegralSquaredSeries_radius :
    xiIntegralSquaredSeries.radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro r
  let w := Real.sqrt (r : ℝ)
  have hw : w^2 = (r : ℝ) := Real.sq_sqrt r.coe_nonneg
  have H : Summable (fun j : ℕ => xiIntegralEvenCoeff j * w^(2*j)) :=
    Complex.summable_ofReal.mp (hasSum_riemannXiRegularized_even_moments w).summable
  convert H using 1
  funext j
  rw [xiIntegralSquaredSeries, FormalMultilinearSeries.ofScalars_norm,
    Complex.norm_real, Real.norm_of_nonneg (xiIntegralEvenCoeff_nonneg j), pow_mul, hw]

theorem xiIntegralSquaredSeries_analytic :
    AnalyticOnNhd ℂ xiIntegralSquaredSeries.sum univ := by
  simpa only [xiIntegralSquaredSeries_radius, Metric.eball_top] using
    xiIntegralSquaredSeries.analyticOnNhd

theorem xiIntegralSquaredSeries_sum_sq (z : ℂ) :
    xiIntegralSquaredSeries.sum (z^2) = ∑' j : ℕ, (xiIntegralEvenCoeff j : ℂ)*z^(2*j) := by
  change FormalMultilinearSeries.ofScalarsSum (fun j => (xiIntegralEvenCoeff j : ℂ)) (z^2) = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  apply tsum_congr
  intro j
  rw [smul_eq_mul, pow_mul]

private theorem xiIntegralSquaredSeries_real (w : ℝ) :
    xiIntegralSquaredSeries.sum ((w:ℂ)^2) = riemannXiRegularized (1/2+(w:ℂ)) := by
  rw [xiIntegralSquaredSeries_sum_sq, ← (hasSum_riemannXiRegularized_even_moments w).tsum_eq]
  apply tsum_congr
  intro j
  unfold xiIntegralEvenCoeff
  push_cast <;> first | rfl | ring

/-- Identity theorem transfer of the verified real-axis sum to the complex plane. -/
theorem xiIntegralSquaredSeries_eq_centered (z : ℂ) :
    xiIntegralSquaredSeries.sum (z^2) = riemannXiRegularized (1/2+z) := by
  have hleft : AnalyticOnNhd ℂ (fun z : ℂ => xiIntegralSquaredSeries.sum (z^2)) univ := by
    intro w _
    have hp : AnalyticAt ℂ (fun z : ℂ => z^(2:ℕ)) w :=
      (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) w).pow 2
    exact AnalyticAt.comp (f := fun z : ℂ => z^(2:ℕ)) (x := w)
      (xiIntegralSquaredSeries_analytic (w^2) (mem_univ _)) hp
  have hright : AnalyticOnNhd ℂ (fun z : ℂ => riemannXiRegularized (1/2+z)) univ := by
    intro w _
    exact (analyticAt_riemannXiRegularized (1/2+w)).comp (by fun_prop)
  have ht : Tendsto (fun w : ℝ => (w:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero] using
        (continuous_ofReal.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero] using hw
  have hfreq : ∃ᶠ w in 𝓝[≠] (0:ℂ),
      xiIntegralSquaredSeries.sum (w^2) = riemannXiRegularized (1/2+w) :=
    ht.frequently (Frequently.of_forall xiIntegralSquaredSeries_real)
  exact congrFun (hleft.eq_of_frequently_eq hright hfreq) z

theorem hasSum_riemannXiRegularized_complex_even_moments (z : ℂ) :
    HasSum (fun j : ℕ => (xiIntegralEvenCoeff j : ℂ)*z^(2*j))
      (riemannXiRegularized (1/2+z)) := by
  rw [← xiIntegralSquaredSeries_eq_centered, xiIntegralSquaredSeries_sum_sq]
  exact (summable_xiIntegralEvenSeries z).hasSum

#print axioms xiIntegralSquaredSeries_radius
#print axioms hasSum_riemannXiRegularized_complex_even_moments

end Nuttall
