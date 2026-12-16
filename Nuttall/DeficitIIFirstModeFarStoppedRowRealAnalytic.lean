import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity
import Nuttall.DeficitIIFirstModeRealOuterNoneAnalytic
import Nuttall.DeficitIIFirstModeFarStoppedRowContinuity

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- The far stopped row is analytic through the real level off its source.
The phase's integer degree is allowed to differ from the length of the
coefficient vector, as it does for the canonical CD rows. -/
theorem firstMode_stopped_far_analytic_real_off_source
    (stop : D10ActualStoppedContour)
    {q p degree : ℕ} {a b u h R lam d ε ρ Xr L η B G Kmax : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0 < u) (hh : 0 < h) (hCross : 0 < χ 0) (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h)
    (hDegree : (q:ℝ)*lam = (degree:ℝ)) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hK : ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax)
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true), y ∈ Icc (-b) b ∧
        ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ bank y-χ y| ≤
          max (stop.Q.c₁/stop.Q.m) 1*ρ)
    (j : Fin 2) :
    ∀ᶠ w : ℂ in cocompact ℂ, w ∉ range (physicalMomentPoint a b χ) →
      w.im = 0 → AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  obtain ⟨r,_,hRadius⟩ := c85_stopped_far_none stop b ρ Kmax χ hK hMid
  have hNorm : Tendsto (fun w : ℂ => ‖w‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  filter_upwards [hNorm.eventually (eventually_gt_atTop r)] with w hw
  intro hSource hIm
  have hAux : ∀ᶠ z : ℂ in 𝓝 w, r < ‖z‖ :=
    ((continuous_id.norm.continuousAt).tendsto).eventually (Ioi_mem_nhds hw)
  have heq : (fun z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp j)
    =ᶠ[𝓝 w] (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) := by
    filter_upwards [hAux] with z hz
    obtain ⟨hDisk,hTag⟩ := hRadius z hz.le
    rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hDisk,hTag]
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hCut : w ∉ curvedCut b χ := by
    intro hz
    exact hSource (by rw [physicalMomentPoint_range_eq hEnds]; exact Or.inl hz)
  have hE := firstMode_outer_exponential_analyticAt_real_off_cut (R:=R) (ε:=ε)
    hu hh hCross haPhys hb₂ hDegree HS.graph.height_pos HS.graph.graph_cont hEnds
    (fun y hy => (HS.graph.graph_value y hy).1) hIm hCut ell
  exact (firstMode_lipRawRow_none_analyticAt_of_exponential HS c ell hI hSource hE j).congr heq

end
end Nuttall.DeficitII
