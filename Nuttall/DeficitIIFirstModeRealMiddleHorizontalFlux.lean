import Nuttall.DeficitICauchyClosedPaneCofinalHorizontal
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion
import Nuttall.DeficitIIFirstModeCentralOpenPaneIdentity
import Nuttall.DeficitIIFirstModeClosedExteriorPanels
import Nuttall.DeficitIIFirstModeOpenedCentralPanelBanks

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open LensCommonCollar LensPhysicalOrientation PhysicalCutClearance OuterLog SzegoLocalTubeBound
open LowerEndpointGraph PhysicalPhaseAdapter
open scoped Topology Matrix Interval
noncomputable section

private theorem firstModeRealCompletedPane
    (L R : ℝ→ℝ) {A B : ℝ} (hZero : (0:ℝ)∈Ioo A B)
    (hL : ContinuousOn L (Icc A B)) (hR : ContinuousOn R (Icc A B))
    (hWidth : ∀ y∈Icc A B, L y<R y) (f H : ℂ→ℂ) (w : ℂ) (hw : w.im∉Icc A B) :
    let S := {z : ℂ | z.im∈Ioo A B ∧ z.re∈Ioo (L z.im) (R z.im)}
    let C := {z : ℂ | z.im∈Icc A B ∧ z.re∈Icc (L z.im) (R z.im)}
    ContinuousOn f S →
    (∀ z∈C, ∃ v, Tendsto f (𝓝[S] z) (𝓝 v)) → EqOn f H S →
    (∀ y∈Ioo A B, IntervalIntegrable
      (fun x : ℝ => H ((x:ℂ)+(y:ℂ)*I) / (((x:ℂ)+(y:ℂ)*I)-w)) volume (L y) (R y)) ∧
    Tendsto (fun y => graphHorizontal (fun z => H z/(z-w)) y (L y) (R y)) (𝓝 0)
      (𝓝 (graphHorizontal (fun z => H z/(z-w)) 0 (L 0) (R 0))) := by
  intro S C hf hTrace hEq
  let xs : Fin (1+1)→ℝ→ℝ := ![L,R]
  have hab := hZero.1.trans hZero.2
  have hSC : ContinuousOn (extendFrom S f) C ∧ EqOn (extendFrom S f) f S :=
    physical_closed_band_face_continuous_completion xs hab (0:Fin 1) hL hR hWidth f hf hTrace
  exact graphHorizontal_closedPane_slice_convergence L R hZero hL hR hWidth
    (extendFrom S f) H w hSC.1 (fun hz => hw hz.1) (fun y hy x hx => by
      have hz : (x:ℂ)+(y:ℂ)*I∈S := by
        simpa [S, Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
          using And.intro hy hx
      exact (hSC.2 hz).trans (hEq hz))

private theorem firstModeRealExteriorPane
    (L R : ℝ→ℝ) {A B : ℝ} (hZero : (0:ℝ)∈Ioo A B)
    (hL : ContinuousOn L (Icc A B)) (hR : ContinuousOn R (Icc A B))
    (hWidth : ∀ y∈Icc A B, L y<R y) (f H : ℂ→ℂ) (w : ℂ) (hw : w.im∉Icc A B)
    (hF : ContinuousOn f {z : ℂ | z.im∈Icc A B ∧ z.re∈Icc (L z.im) (R z.im)})
    (hEq : EqOn f H {z : ℂ | z.im∈Ioo A B ∧ z.re∈Ioo (L z.im) (R z.im)}) :
    (∀ y∈Ioo A B, IntervalIntegrable
      (fun x : ℝ => H ((x:ℂ)+(y:ℂ)*I) / (((x:ℂ)+(y:ℂ)*I)-w)) volume (L y) (R y)) ∧
    Tendsto (fun y => graphHorizontal (fun z => H z/(z-w)) y (L y) (R y)) (𝓝 0)
      (𝓝 (graphHorizontal (fun z => H z/(z-w)) 0 (L 0) (R 0))) :=
  graphHorizontal_closedPane_slice_convergence L R hZero hL hR hWidth f H w hF
    (fun hz => hw hz.1) (fun _ hy _ hx => hEq (by
      simpa [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using And.intro hy hx))


set_option maxHeartbeats 4800000 in
set_option maxRecDepth 4096 in
/-- The actual first-mode horizontal Cauchy flux crosses the real level
continuously. All four analytic panels and their ordinary old-cut
limits arise from the same raw branches, weight and coefficient. -/
theorem firstMode_stopped_H_real_middle_horizontal_flux_tendsto
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (c : Fin p → ℂ)
    {a b u h R lam d ε Xr ρ L η B Gcap α β frameL frameR : ℝ} {χ χ₂ : ℝ→ℝ}
    {U W : Set ℂ}
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0-ρ) (hρ : 0 < ρ)
    (h0 : (0:ℝ) ∈ Ioo α β)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hCal : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (hY : Icc α β ⊆ Ioo (-b+ρ) (b-ρ))
    (hCenter : ∀ tip, (stop.E tip).chart.tip.im = if tip then b else -b)
    (hRadius : ∀ tip, (stop.E tip).ρ = ρ)
    (hMiddle : Icc α β ⊆ Ioo
      (((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q)
      (-(((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q)))
    (hLeft : ∀ y ∈ Icc α β, a ≤ χ y-ρ)
    (hFrameL : ∀ y ∈ Icc α β, frameL < χ y-ρ)
    (hFrameR : ∀ y ∈ Icc α β, χ y+ρ < frameR)
    (hχ₁ : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hχ₁C : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχ₂ : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ y) y)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hDom : ∀ z : ℂ, z.im ∈ Icc α β → χ z.im-ρ ≤ z.re → z.re ≤ χ z.im+ρ →
      z ∈ firstModeLogDomain d)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (w : ℂ) (hw : w.im ∉ Icc α β) (j : Fin 2) :
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell
    let Fw := fun z : ℂ => (H z).ofLp j/(z-w)
    (∀ y ∈ Ioo α β, IntervalIntegrable
      (fun x : ℝ => Fw ((x:ℂ)+(y:ℂ)*I)) volume frameL frameR) ∧
    Tendsto (fun y => graphHorizontal Fw y frameL frameR) (𝓝 0)
      (𝓝 (graphHorizontal Fw 0 frameL frameR)) := by
  intro ell H Fw
  let gL : ℝ→ℝ := fun _ => frameL
  let gR : ℝ→ℝ := fun _ => frameR
  let lL := fun y => χ y-ρ
  let lR := fun y => χ y+ρ
  let Hc : ℂ→ℂ := fun z => (H z).ofLp j
  let raw := fun r z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell r z).ofLp j
  have hY' : Icc α β ⊆ Ioo (-b) b := by
    intro y hy
    have t := hY hy
    exact ⟨by linarith only [t.1,hρ],by linarith only [t.2,hρ]⟩
  have hχC : ContinuousOn χ (Icc α β) :=
    HS.graph.graph_cont.mono (fun y hy => Ioo_subset_Icc_self (hY' hy))
  have hLC : ContinuousOn lL (Icc α β) := hχC.sub continuousOn_const
  have hRC : ContinuousOn lR (Icc α β) := hχC.add continuousOn_const
  have hLW (y : ℝ) (_ : y∈Icc α β) : lL y<χ y := sub_lt_self _ hρ
  have hRW (y : ℝ) (_ : y∈Icc α β) : χ y<lR y := lt_add_of_pos_right _ hρ
  have hDisk (z : ℂ) (hz : z.im∈Ioo α β) (tip : Bool) :
      (stop.E tip).ρ ≤ ‖z-(stop.E tip).chart.tip‖ := by
    have hz' := hY (Ioo_subset_Icc_self hz)
    have hn := Complex.abs_im_le_norm (z-(stop.E tip).chart.tip)
    rw [Complex.sub_im,hCenter tip] at hn
    rw [hRadius tip]
    cases tip
    · simp only [Bool.false_eq_true, if_false] at hn
      have hm := (le_abs_self (z.im - -b)).trans hn
      linarith only [hz'.1,hm]
    · simp only [if_pos rfl] at hn
      have hm := (neg_le_abs (z.im - b)).trans hn
      linarith only [hz'.2,hm]
  have hLabel (right inner : Bool) {z : ℂ}
      (hz : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right inner) :
      raw (if inner then some (!right) else none) z = Hc z := by
    have h1 := firstMode_stopped_H_eq_central_open_pane_raw stop q p a b u h R lam d ε ρ χ c ell
      hρ (hDisk z hz.1) hz (hMiddle (Ioo_subset_Icc_self hz.1))
    exact congrArg (fun z : D8Row => z.ofLp j) h1.symm
  obtain ⟨hAl,hBl⟩ := firstMode_opened_central_panel_analytic_and_ordinary_limits
    (q:=q) hu hh hd hCross haPhys hb₂ hDegree hCal hρ hY' hLeft HS hχ₁ hχ₁C hχ₂ c hI hDom false j
  obtain ⟨hAr,hBr⟩ := firstMode_opened_central_panel_analytic_and_ordinary_limits
    (q:=q) hu hh hd hCross haPhys hb₂ hDegree hCal hρ hY' hLeft HS hχ₁ hχ₁C hχ₂ c hI hDom true j
  have hExt := (firstMode_none_row_analytic_on_exterior_panels_across_real
    (h:=h) (R:=R) (lam:=lam) (ε:=ε) hu hh hd (by linarith only [hCross,hρ]) haPhys hb₂ hDegree hρ hY' HS c ell hI j).continuousOn
  have hEL : ContinuousOn (raw none) {z : ℂ | z.im∈Icc α β ∧ z.re∈Icc (gL z.im) (lL z.im)} :=
    hExt.mono (fun _ hz => ⟨hz.1,Or.inl hz.2.2⟩)
  have hER : ContinuousOn (raw none) {z : ℂ | z.im∈Icc α β ∧ z.re∈Icc (lR z.im) (gR z.im)} :=
    hExt.mono (fun _ hz => ⟨hz.1,Or.inr hz.2.1⟩)
  obtain ⟨i₀,t₀⟩ := firstModeRealExteriorPane gL lL h0 continuousOn_const hLC hFrameL (raw none) Hc w hw hEL
    (fun _ hz => hLabel false false hz)
  obtain ⟨i₁,t₁⟩ := firstModeRealCompletedPane lL χ h0 hLC hχC hLW (raw (some true)) Hc w hw
    hAl.continuousOn hBl (fun _ hz => hLabel false true hz)
  obtain ⟨i₂,t₂⟩ := firstModeRealCompletedPane χ lR h0 hχC hRC hRW (raw (some false)) Hc w hw
    hAr.continuousOn hBr (fun _ hz => hLabel true true hz)
  obtain ⟨i₃,t₃⟩ := firstModeRealExteriorPane lR gR h0 hRC continuousOn_const hFrameR (raw none) Hc w hw hER
    (fun _ hz => hLabel true false hz)
  have hIn (y : ℝ) (hy : y∈Ioo α β) : IntervalIntegrable
      (fun x : ℝ => Fw ((x:ℂ)+(y:ℂ)*I)) volume frameL frameR :=
    (((i₀ y hy).trans (i₁ y hy)).trans (i₂ y hy)).trans (i₃ y hy)
  refine ⟨hIn,?_⟩
  have hAdd (y : ℝ) (hy : y∈Ioo α β) :
      graphHorizontal Fw y frameL (lL y) + graphHorizontal Fw y (lL y) (χ y) +
      graphHorizontal Fw y (χ y) (lR y) + graphHorizontal Fw y (lR y) frameR =
      graphHorizontal Fw y frameL frameR := by
    unfold graphHorizontal
    rw [intervalIntegral.integral_add_adjacent_intervals (i₀ y hy) (i₁ y hy),
      intervalIntegral.integral_add_adjacent_intervals ((i₀ y hy).trans (i₁ y hy)) (i₂ y hy),
      intervalIntegral.integral_add_adjacent_intervals
        (((i₀ y hy).trans (i₁ y hy)).trans (i₂ y hy)) (i₃ y hy)]
  have ht := ((t₀.add t₁).add t₂).add t₃
  change Tendsto (fun y => graphHorizontal Fw y frameL (lL y) +
    graphHorizontal Fw y (lL y) (χ y) + graphHorizontal Fw y (χ y) (lR y) +
    graphHorizontal Fw y (lR y) frameR) (𝓝 0)
    (𝓝 (graphHorizontal Fw 0 frameL (lL 0) + graphHorizontal Fw 0 (lL 0) (χ 0) +
      graphHorizontal Fw 0 (χ 0) (lR 0) + graphHorizontal Fw 0 (lR 0) frameR)) at ht
  rw [hAdd 0 h0] at ht
  have hN : ∀ᶠ y : ℝ in 𝓝 0, y∈Ioo α β := Ioo_mem_nhds h0.1 h0.2
  exact ht.congr' (hN.mono (fun y hy => hAdd y hy))


end
end Nuttall.DeficitII
