import Nuttall.DeficitIActualStoppedHDecayCocompact
import Nuttall.DeficitIMellinActualRawNoneHAnalytic
import Nuttall.DeficitIMellinActualMiddleExteriorPanelsAcrossReal

namespace Nuttall.DeficitI
open Complex Set Filter Metric Bornology TruncatedDeformation CurvedRoot MeasureTheory
open LensCommonCollar PhysicalCutClearance SzegoLocalTubeBound OuterLog HomogeneousRow
open scoped Topology Interval Matrix
noncomputable section

set_option maxHeartbeats 2500000 in
/-- Both literal vertical walls of sufficiently large squares are
in the raw-none branch for their whole height, away from the original
source and pole. At y=0 use the checked across-real exterior panel,
including on the left (where d·Re>128 would be false). -/
theorem actual_stopped_H_eventually_growing_square_wall_continuity_and_ambient
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (c : Fin p → ℂ)
    {a b u h R₀ lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} (ell pole : ℂ)
    (hρ : 0 < ρ) (hρb : ρ < b) (hb : 0 < b) (hu : 0 < u) (hh : 0 < h)
    (haPhys : a = u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell none
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    H =ᶠ[cocompact ℂ] raw →
    ∀ᶠ T : ℝ in atTop, 0<T ∧ ∀ (right : Bool) (j : Fin 2),
      (∀ y : ℝ, ContinuousAt (fun z => (H z).ofLp j)
        (cartPoint (if right then T else -T) y)) ∧
      Continuous (fun y : ℝ =>
        let z := cartPoint (if right then T else -T) y
        (H z).ofLp j / (z-pole) * I) := by
  intro ε d H raw hdEq hClear hg hRaw
  have hχ := HS.graph.graph_cont
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (y : ℝ) (hy : y∈Ioo (-b) b) : a<χ y := (HS.graph.graph_value y hy).1
  rw [← Metric.cobounded_eq_cocompact] at hRaw
  obtain ⟨R,_,hLarge⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hRaw
  have hC0 : cartPoint (χ 0) 0 ∈ curvedCut b χ := by
    change (cartPoint (χ 0) 0).im ∈ Icc (-b) b ∧
      (cartPoint (χ 0) 0).re = χ (cartPoint (χ 0) 0).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨by linarith,hb.le⟩,rfl⟩
  have hX0 : |χ 0| ≤ Kmax := by
    have h := (Complex.abs_re_le_norm (cartPoint (χ 0) 0)).trans
      (HT.cut_geometry.pointwise _ hC0).2.2
    simpa only [cartPoint_re] using h
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (R+1),
    eventually_ge_atTop (Kmax+ρ+1),eventually_ge_atTop (|a|+1),
    eventually_ge_atTop (|pole.re|+1)] with T hT hTR hTK hTa hTp
  have hTp' : 0<T := zero_lt_one.trans_le hT
  refine ⟨hTp',?_⟩
  intro right j
  let x := if right then T else -T
  let P := fun y : ℝ => cartPoint x y
  have hx : |x|=T := by cases right <;> simp [x,abs_of_pos hTp']
  have hP : Continuous P := by
    unfold P cartPoint
    fun_prop
  have hH : ∀ y : ℝ, ContinuousAt (fun z => (H z).ofLp j) (P y) := by
    intro y
    let z := P y
    have hNorm : T≤‖z‖ := by
      have h := Complex.abs_re_le_norm z
      simpa only [z,P,cartPoint_re,hx] using h
    have hSrc : z∉range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq hEnds]
      rintro (hK|hA)
      · have hBound := (HT.cut_geometry.pointwise z hK).2.2
        linarith only [hNorm,hBound,hTK,hρ]
      · have hEq : z.re = a := hA.1
        have h := congrArg abs hEq
        simp only [z,P,cartPoint_re,hx] at h
        linarith only [h,hTa]
    have hEq : (fun w => (H w).ofLp j) =ᶠ[𝓝 z] (fun w => (raw w).ofLp j) := by
      have hN : ∀ᶠ w : ℂ in 𝓝 z, R<‖w‖ :=
        continuous_norm.continuousAt.eventually (Ioi_mem_nhds (by linarith only [hNorm,hTR]))
      filter_upwards [hN] with w hw
      exact congrArg (fun v : D8Row => v.ofLp j) (hLarge (show w ∈ (ball (0:ℂ) R)ᶜ by
        rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
        exact hw.le))
    have hz : z.im=y := cartPoint_im _ _
    have hRawA : AnalyticAt ℂ (fun w => (raw w).ofLp j) z := by
      by_cases hY : y=0
      · have hBand : Icc (0:ℝ) 0 ⊆ Ioo (-b+ρ) (b-ρ) := by
          intro t ht
          have ht0 : t=0 := le_antisymm ht.2 ht.1
          exact ⟨by linarith only [hρb,ht0],by linarith only [hρb,ht0]⟩
        have hZ : z.im∈Icc (0:ℝ) 0 ∧ (z.re≤χ z.im-ρ ∨ χ z.im+ρ≤z.re) := by
          rw [hz,hY]
          refine ⟨⟨le_rfl,le_rfl⟩,?_⟩
          have hU := (abs_le.mp hX0).2
          have hL := (abs_le.mp hX0).1
          have hRe : z.re=x := cartPoint_re _ _
          rw [hRe]
          cases right <;> simp only [x,Bool.false_eq_true,if_false,if_true]
          · exact Or.inl (by linarith only [hL,hTK])
          · exact Or.inr (by linarith only [hU,hTK])
        have H0 := actual_mellin_middle_exterior_none_analytic_on_panel_across_real
          (R:=R₀) hq τ hX c hu hh haPhys hb₂ hDegree hb hρ hBand HT HS ell hdEq hClear hg j z hZ
        exact H0
      · have hI : z.im ≠ 0 := fun he => hY (hz.symm.trans he)
        exact actual_mellin_raw_none_H_entry_analyticAt_nonreal_off_source
          (u:=u) (h:=h) (R:=R₀) (lam:=lam) hq τ hX c hρ.le hb hu
          HT HS hχ hEnds hRight hSrc hI ell hdEq hClear hg j
    exact hRawA.continuousAt.congr hEq.symm
  refine ⟨hH,?_⟩
  apply continuous_iff_continuousAt.mpr
  intro y
  have hn : P y-pole ≠ 0 := by
    intro he
    have heq : P y=pole := sub_eq_zero.mp he
    have hr := congrArg (fun w : ℂ => |w.re|) heq
    simp only [P,cartPoint_re,hx] at hr
    linarith only [hr,hTp]
  have hPAt : ContinuousAt P y := hP.continuousAt
  have hA : ContinuousAt ((fun z => (H z).ofLp j) ∘ P) y := (hH y).comp hPAt
  have hB : ContinuousAt (fun y : ℝ => P y-pole) y := hP.continuousAt.sub continuousAt_const
  exact (hA.div hB hn).mul continuousAt_const


/-- Compatibility projection: both weighted vertical parameterizations
are continuous on each sufficiently large physical square. -/
theorem actual_stopped_H_eventually_growing_square_wall_continuity
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (c : Fin p → ℂ)
    {a b u h R₀ lam dTube Xr δ Kmax ρ M L η B Gcap : ℝ} {χ : ℝ → ℝ}
    {U V W : Set ℂ} (ell pole : ℂ)
    (hρ : 0 < ρ) (hρb : ρ < b) (hb : 0 < b) (hu : 0 < u) (hh : 0 < h)
    (haPhys : a = u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell none
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    H =ᶠ[cocompact ℂ] raw →
    ∀ᶠ T : ℝ in atTop, 0<T ∧ ∀ (right : Bool) (j : Fin 2),
      Continuous (fun y : ℝ =>
        let z := cartPoint (if right then T else -T) y
        (H z).ofLp j / (z-pole) * I) := by
  intro ε d H raw hdEq hClear hg hRaw
  have h := actual_stopped_H_eventually_growing_square_wall_continuity_and_ambient E Q F
    hq τ hX c (R₀:=R₀) ell pole hρ hρb hb hu hh haPhys hb₂ hDegree HT HS hdEq hClear hg hRaw
  filter_upwards [h] with T hT
  exact ⟨hT.1,fun right j => (hT.2 right j).2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_eventually_growing_square_wall_continuity_and_ambient
#print axioms Nuttall.DeficitI.actual_stopped_H_eventually_growing_square_wall_continuity
