import Nuttall.DeficitIIFirstModeEndpointClosedSourceActualModelSupport
import Nuttall.DeficitIIFirstModeEndpointClosedModelComponentBound
import Nuttall.DeficitIIFirstModeEndpointClosedModelCompact
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Either literal endpoint bank is square integrable on the full native
arclength support. No bound on displaced probes is assumed. -/
theorem firstMode_refined_endpoint_raw_bank_memLp
    (G : D10ActualStoppedContour)
    (tip right : Bool) (piece : Option Bool) (ρ : ℝ) (stop : Bool → Bool → ℝ)
    {gL cm gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL cm gU lL rL u₀ u₁)
    (hCollar : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*ρ)
    (j : D8StoppedArcIndex G.E G.N G.R)
    (hParent : j.1 = actualEndpointProfileParent tip right piece)
    {Lc F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hZ : (G.E tip).chart.Z = D.Z)
    {q p : ℕ} {a b u h R lam d ε M Xr L η B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hρ : ρ ∈ Ioc 0 (min G.Q.ρmax (G.Q.my*(G.Q.S-G.Q.t₁)/(8*G.Q.V*(G.Q.C₁+1)))))
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hEnd : stop tip right ∈ Icc G.Q.lower G.Q.upper)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : (G.E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hb : 0 < b) (hDepth : G.Q.V*G.Q.S ≤ b) (hEnds : χ (-b)=a ∧ χ b=a)
    (c : Fin p → ℂ) (ell : ℂ) (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (tag : Option Bool) :
    let A := d10StoppedSource G.E G.N G.R j
    (volume : Measure ℝ) A.support < ⊤ →
    MemLp (fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell tag (A.point s))
      2 ((volume : Measure ℝ).restrict A.support) := by
  classical
  intro A hVol
  let side := endpointLensUpper tip right
  let exit := ((G.E tip).collar side).start
  let K₀ := D.Z '' modelSupport ρ G.Q.c₁ G.Q.C₁ exit (stop tip right) side
  let F := firstModeLipRawRow q p a b u h R lam d ε χ c ell tag
  have he₀ : 0 < exit := ((G.E tip).collar side).start_pos
  have he : exit ≤ G.Q.C₁*ρ := by
    have H := ((G.E tip).collar side).regular.ordered
    rw [hCollar] at H
    exact H
  have hhi : stop tip right ≤ G.Q.S := by
    have H := hEnd.2
    unfold Scales.upper at H
    linarith only [H,G.Q.t₁_lt_S]
  have hlo := (G.Q.transition_radius ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩).trans hEnd.1
  have hComp : IsCompact K₀ :=
    firstMode_endpoint_closed_model_image_compact C side hρ.1 hSmall he₀ he hlo hhi
  have hK : ∀ s ∈ A.support, A.point s ∈ K₀ := by
    intro s hs
    have hc : A.point s ∈ A.closedSource := subset_closure ⟨s,hs,rfl⟩
    have H := firstMode_refined_endpoint_closed_source_mem_actual_model_support
      G tip right piece ρ stop N hCollar j hParent (A.point s) hc
    rw [hZ] at H
    exact H
  have hCont : ContinuousOn F K₀ := by
    intro w hw
    have hProd : Tendsto (fun z => (F z).ofLp) (𝓝 w) (𝓝 ((F w).ofLp)) := by
      apply tendsto_pi_nhds.mpr
      intro k
      exact (firstMode_endpoint_closed_model_both_raw_analytic tip D C HS
        hAxis side hρ hSmall he₀ he hEnd hTube hA hb hDepth hEnds hw c ell hd hu hI tag k).continuousAt
    have hh : ContinuousAt F w :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hProd
    exact hh.continuousWithinAt
  have hF : Measurable (K₀.piecewise F (fun _ => 0)) :=
    hCont.measurable_piecewise continuousOn_const hComp.isClosed.measurableSet
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict A.support) :=
    isFiniteMeasure_restrict.mpr hVol.ne
  have hEq : (fun s => (K₀.piecewise F (fun _ => 0)) (A.point s)) =ᵐ[(volume : Measure ℝ).restrict A.support]
      (fun s => F (A.point s)) := by
    filter_upwards [ae_restrict_mem A.support_measurable] with s hs
    simp [Set.piecewise,hK s hs]
  obtain ⟨L₀,hL⟩ := (hComp.image_of_continuousOn hCont.norm).bddAbove
  apply MemLp.of_bound ((hF.comp A.point_measurable).aestronglyMeasurable.congr hEq) L₀
  filter_upwards [ae_restrict_mem A.support_measurable] with s hs
  exact hL ⟨A.point s,hK s hs,rfl⟩

end
end Nuttall.DeficitII
