import Nuttall.DeficitIIFirstModeNativeMiddleBand
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- On a closed regular height trim the actual raw first-mode branch
has an L² bound. This uses analyticity of the fixed literal branch
away from the old source, not a bound for one-point probe limits. -/
theorem firstMode_middle_raw_row_memLp_on_regular_height_trim
    {q p : ℕ} {a b u h R lam d ε Xr L η B K α β : ℝ} {χ g : ℝ → ℝ}
    {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u) (c : Fin p → ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tag : Option Bool)
    (hg : ContinuousOn g (Icc α β))
    (hHeight : ∀ y∈Icc α β, y∈Ioo (-b) b ∧ y≠0)
    (hRail : ∀ y∈Icc α β, χ y≠g y)
    (hTube : ∀ y∈Icc α β, cartPoint (g y) y∈U) :
    let ell := upperVerticalGConstant a u h R lam ε
    let bank := fun y => firstModeLipRawRow q p a b u h R lam d ε χ c ell tag
      (cartPoint (g y) y)
    ContinuousOn bank (Icc α β) ∧ MemLp bank 2 (volume.restrict (Icc α β)) := by
  classical
  intro ell bank
  let w := fun y => cartPoint (g y) y
  let Raw := firstModeLipRawRow q p a b u h R lam d ε χ c ell tag
  have hw : ContinuousOn w (Icc α β) := by
    change ContinuousOn (fun y => cartPoint (g y) y) (Icc α β)
    unfold cartPoint
    fun_prop (disch := assumption)
  have hB : ContinuousOn bank (Icc α β) := by
    intro y hy
    obtain ⟨hyI,hy0⟩ := hHeight y hy
    have hOff : w y ∉ range (physicalMomentPoint a b χ) := by
      rintro ⟨t,ht⟩
      have hty : t=y := by
        simpa only [physicalMomentPoint_im,w,cartPoint_im] using congrArg Complex.im ht
      subst t
      have hre := congrArg Complex.re ht
      rw [physicalMomentPoint,if_pos hyI,cartPoint_re] at hre
      exact hRail y hy (by simpa only [w,cartPoint_re] using hre)
    have hIm : (w y).im≠0 := by simpa only [w,cartPoint_im] using hy0
    have hDom : w y∈firstModeLogDomain d := HS.tube_subset (hTube y hy)
    have hCoord (j : Fin 2) : ContinuousAt (fun z => (Raw z).ofLp j) (w y) :=
      (firstModeLipRawRow_analyticAt_signed (q:=q) (h:=h) (R:=R) (lam:=lam)
        (ε:=ε) (V:=firstModeLogDomain d) HS hd hu c ell tag hI hOff hIm (Or.inr hDom) j).continuousAt
    have hP : Tendsto (fun z => (Raw z).ofLp) (𝓝 (w y)) (𝓝 ((Raw (w y)).ofLp)) :=
      tendsto_pi_nhds.mpr (fun j => (hCoord j).tendsto)
    have hR : ContinuousAt Raw (w y) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hP
    exact hR.comp_continuousWithinAt (hw y hy)
  refine ⟨hB,?_⟩
  let A : Set ℝ := Icc α β
  let μ : Measure ℝ := volume.restrict A
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let bank₀ := A.piecewise bank (fun _ => 0)
  have hM : Measurable bank₀ := hB.measurable_piecewise continuousOn_const measurableSet_Icc
  have hAE : ∀ᵐ y ∂μ, y∈A := ae_restrict_mem measurableSet_Icc
  have hEq : bank₀ =ᵐ[μ] bank := by
    filter_upwards [hAE] with y hy
    exact Set.piecewise_eq_of_mem A bank (fun _ => 0) hy
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  apply MemLp.of_bound (hM.aestronglyMeasurable.congr hEq) C
  filter_upwards [hAE] with y hy
  exact hC y hy

end
end Nuttall.DeficitII
