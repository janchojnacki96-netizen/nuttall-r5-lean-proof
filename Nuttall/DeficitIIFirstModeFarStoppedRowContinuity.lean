import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity
import Nuttall.DeficitIIFirstModeExteriorAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- The actual stopped row is continuous far from the finite
deformation, at any nonreal point off the original moment source.
The same existing C85 radius excludes both disks and every active
label throughout a neighborhood. -/
theorem firstMode_stopped_far_continuous_off_source
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B G Kmax : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0 < u) (hd : 0 < d) (c : Fin p → ℂ) (ell : ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hK : ∀ z ∈ curvedCut b χ, ‖z‖ ≤ Kmax)
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true), y ∈ Icc (-b) b ∧
        ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ bank y-χ y| ≤
          max (stop.Q.c₁/stop.Q.m) 1*ρ)
    (j : Fin 2) :
    ∀ᶠ w : ℂ in cocompact ℂ, w ∉ range (physicalMomentPoint a b χ) →
      w.im ≠ 0 → ContinuousAt (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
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
  have hAnal := firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam)
    HS hd hu c ell none hI hSource hIm (Or.inl rfl) j
  exact (hAnal.congr heq).continuousAt

end
end Nuttall.DeficitII
