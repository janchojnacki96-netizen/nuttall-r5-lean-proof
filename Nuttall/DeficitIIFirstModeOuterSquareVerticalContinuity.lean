import Nuttall.DeficitIIFirstModeFarStoppedRowRealAnalytic
import Nuttall.DeficitIIFirstModeOuterSquareMeasurable

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- Continuity of the actual stopped row on both large vertical square
walls, including their real points. The exterior contour has no point
on these walls, because its unbounded rays have fixed real part. -/
theorem firstMode_stopped_vertical_walls_continuous
    (stop : D10ActualStoppedContour)
    {q p degree : ℕ} {a b u h R lam d ε ρ Xr L η B G Kmax δ : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0 < u) (hd : 0 < d) (hh : 0 < h) (hCross : 0 < χ 0) (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (degree:ℝ)) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true), y ∈ Icc (-b) b ∧
        ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ bank y-χ y| ≤
          max (stop.Q.c₁/stop.Q.m) 1*ρ)
    (j : Fin 2) :
    let H := fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j
    ∀ᶠ T : ℝ in atTop, ∀ t∈Icc (-T) T,
      ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t) := by
  intro H
  have hK : ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax := fun z hz => (HK.pointwise z hz).2.2
  have hn := firstMode_stopped_far_continuous_off_source (h:=h) (R:=R) (lam:=lam) (ρ:=ρ)
    stop HS hu hd c ell hI hK hMid j
  have hr := firstMode_stopped_far_analytic_real_off_source (R:=R) (ρ:=ρ) stop
    HS hu hh hCross haPhys hb₂ hDegree c ell hI hK hMid j
  have hall : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ range (physicalMomentPoint a b χ) →
      ContinuousAt H z := by
    filter_upwards [hn,hr] with z hN hR hz
    by_cases hz0 : z.im = 0
    · exact (hR hz hz0).continuousAt
    · exact hN hz hz0
  rw [← Metric.cobounded_eq_cocompact] at hall
  obtain ⟨r₀,_,hF⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hall
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop r₀,
    eventually_ge_atTop (Kmax+1),eventually_ge_atTop (|a|+1)] with T ht hR hKmax ha
  have hv (x t : ℝ) (hx : |x|=T) : ContinuousAt H (cartPoint x t) := by
    have hz := Complex.abs_re_le_norm (cartPoint x t)
    rw [cartPoint_re,hx] at hz
    have hc : cartPoint x t ∈ (ball (0:ℂ) r₀)ᶜ := by
      rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
      exact hR.trans hz
    apply hF hc
    rw [physicalMomentPoint_range_eq (And.intro HS.graph.left_end HS.graph.right_end)]
    rintro (hk|hy)
    · have hb := hK _ hk
      linarith only [hKmax,hb,hz]
    · have hxa : x = a := by simpa only [cartPoint_re] using hy.1
      rw [hxa] at hx
      linarith only [hx,ha]
  have hpos : |T|=T := abs_of_nonneg (zero_le_one.trans ht)
  intro t _
  exact ⟨hv (-T) t ((abs_neg T).trans hpos),hv T t hpos⟩

end
end Nuttall.DeficitII
