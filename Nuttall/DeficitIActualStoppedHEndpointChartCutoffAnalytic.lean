import Nuttall.DeficitIActualStoppedHEndpointChartCutoffRawNone
import Nuttall.DeficitIMellinActualRawNoneHAnalytic

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology
noncomputable section

/-- At either artificial endpoint chart cutoff the literal H extends
holomorphically across the cutoff itself, at a nonreal point off the
actual original source and the actual disk/height interfaces. There
is no spurious contour contribution from the chart boundary. -/
theorem actual_stopped_H_analyticAt_endpoint_chart_cutoff
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool→ℂ→ℂ) (tip : Bool)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hFront : Q.R≤‖w-(E tip).chart.tip‖ ∨ Q.S≤‖F tip w‖)
    (hAt : if tip then d8ActualStoppedLensSeam E Q true<w.im
      else w.im<d8ActualStoppedLensSeam E Q false)
    (hDisk : ∀ j, (E j).ρ<‖w-(E j).chart.tip‖)
    (hb : 0<b) (hu : 0<u)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hSource : w∉range (physicalMomentPoint a b χ)) (hIm : w.im≠0) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro ε d hdEq ha hg j
  have hRaw := actual_mellin_raw_none_H_entry_analyticAt_nonreal_off_source
    (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c hρ.1.le hb hu HT HS hχ hEnds hRight
    hSource hIm ell hdEq ha hg j
  have hE := actual_stopped_H_eventually_raw_none_at_endpoint_chart_cutoff
    E Q F F₁ F₂ Z₁ tip C hρ hSmall hPad hWidth hOrder q p a b u h R lam d ε χ c ell hFront hAt hDisk
  apply hRaw.congr
  exact hE.symm.mono (fun _ hz => congrArg (fun v : D8Row => v.ofLp j) hz)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_analyticAt_endpoint_chart_cutoff
