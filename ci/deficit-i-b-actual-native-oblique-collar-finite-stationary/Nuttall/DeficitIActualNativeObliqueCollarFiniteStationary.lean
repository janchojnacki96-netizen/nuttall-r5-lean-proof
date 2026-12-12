import Nuttall.DeficitICauchyNativeEndpointInjective
import Nuttall.DeficitIFiniteAnalyticHeightCritical
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Nuttall.DeficitI
open Complex Set Metric Filter
open scoped Topology
noncomputable section

/-- A certified nonhorizontal velocity at any point of the genuine
open model ray implies finitely many physical stationary radii in the
whole closed collar, and therefore finitely many stationary heights.
No regularity or transversality is assumed at the zeros themselves. -/
theorem actual_oblique_collar_finite_stationary_heights_of_anchor
    (E : CauchyLensEndpointAssemblyData) (k : Bool)
    (hStop : (E.collar k).stop<E.chart.R)
    {r₀ : ℝ} (hr₀ : r₀∈Ioo (-E.chart.R) E.chart.R)
    (hSeed : (E.chart.velocity (E.collar k).side r₀).im≠0) :
    let T := E.collar k
    let P := E.chart.point T.side
    let V := E.chart.velocity T.side
    let K := {r∈Icc T.start T.stop | (V r).im=0}
    K.Finite ∧ ((fun r => (P r).im) '' K).Finite := by
  intro T P V K
  let C := E.chart
  let v := cauchyAiryLensDirection T.side
  let U := Ioo (-C.R) C.R
  let J := Icc T.start T.stop
  let ψ : ℝ → ℂ := fun x => v*(x:ℂ)
  let f : ℝ → ℝ := fun x => (deriv C.Z (ψ x) * v).im
  have hJU : J ⊆ U := by
    intro r hr
    exact ⟨by linarith only [T.start_pos,C.R_nonneg,hr.1], hr.2.trans_lt hStop⟩
  have hOpen (r : ℝ) (hr : r ∈ U) : ψ r ∈ ball (0:ℂ) C.R := by
    change v*(r:ℂ)∈ball (0:ℂ) C.R
    rw [mem_ball,dist_zero_right,norm_mul,cauchyAiryLensDirection_unit,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr hr
  have hD : DifferentiableOn ℂ C.Z (ball (0:ℂ) C.R) :=
    fun z hz => (C.deriv z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  have hA : AnalyticOnNhd ℂ C.Z (ball (0:ℂ) C.R) :=
    hD.analyticOnNhd isOpen_ball
  have hVel (r : ℝ) (hr : r∈U) : f r = (V r).im := by
    have he := (C.deriv (ψ r) (ball_subset_closedBall (hOpen r hr))).deriv
    change (deriv C.Z (ψ r)*v).im=(C.W (ψ r)*v).im
    rw [he]
  have hAnalytic : AnalyticOnNhd ℝ f U := by
    intro r hr
    have hLin : AnalyticAt ℝ ψ r := analyticAt_const.mul (Complex.ofRealCLM.analyticAt r)
    have hLocal : AnalyticAt ℂ (deriv C.Z) (ψ r) := hA.deriv _ (hOpen r hr)
    have hComp : AnalyticAt ℝ (fun x : ℝ => deriv C.Z (ψ x)) r :=
      hLocal.restrictScalars.comp hLin
    have hMult : AnalyticAt ℝ (fun x : ℝ => deriv C.Z (ψ x)*v) r :=
      hComp.mul analyticAt_const
    have hIm : AnalyticAt ℝ Complex.im (deriv C.Z (ψ r)*v) :=
      Complex.imCLM.analyticAt _
    exact hIm.comp (f := fun x : ℝ => deriv C.Z (ψ x)*v) hMult
  have hSeed' : f r₀ ≠ 0 := by rwa [hVel r₀ hr₀]
  have hFin := finite_height_critical_on_compact_analytic_piece
    isCompact_Icc hJU (convex_Ioo _ _).isPreconnected hAnalytic hr₀ hSeed'
  have hK : K.Finite := hFin.subset (by
    intro r hr
    change r ∈ J ∧ (V r).im=0 at hr
    exact ⟨hr.1,(hVel r (hJU hr.1)).trans hr.2⟩)
  exact ⟨hK,hK.image _⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_oblique_collar_finite_stationary_heights_of_anchor
