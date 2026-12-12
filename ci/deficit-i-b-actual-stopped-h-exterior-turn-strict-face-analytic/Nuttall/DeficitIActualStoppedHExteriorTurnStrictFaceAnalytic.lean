import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIActualTurnAngularThresholdContinuity
import Nuttall.DeficitIMellinActualExteriorFixedHAnalytic

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory HomogeneousRow TruncatedDeformation CurvedRoot
open PhysicalCutClearance OuterLog SzegoLocalTubeBound LensCommonCollar LensEndpointAngles
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1100000 in
/-- Analytic interior of a literal exterior turn-annulus face of stopped H.
Both actual curved angular thresholds are permitted to vary with radius;
neither is crossed locally at a strict face interior. The original
source and genuine lens edges are not included in this receipt. -/
theorem actual_stopped_H_exterior_turn_strict_face_entry_analyticAt
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hρ : 0 < ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (tip : Bool) (ell : ℂ)
    {F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (C : Chart Q (E tip).chart.tip (F tip) F₁ F₂ Z Z₁ σ)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hOut : ∀ t : Bool, (E t).ρ < ‖w-(E t).chart.tip‖)
    (hY : if tip then d8ActualStoppedLensSeam E Q true < w.im
          else w.im < d8ActualStoppedLensSeam E Q false)
    (hC : d8ActualStoppedEndpointChartRegion E Q F tip w)
    (hSmall : 2*Q.c₁ ≤ Q.C₁)
    (hModel : ‖F tip w‖ ∈ Icc (Q.C₁*ρ) (2*(Q.C₁*ρ)))
    (hSlit : F tip w ∈ Complex.slitPlane)
    (hOff : w ∉ range (physicalMomentPoint a b χ)) (hIm : w.im ≠ 0) :
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    (F tip w).arg ≠ θ (‖F tip w‖^2) →
    (F tip w).arg ≠ -θ (‖F tip w‖^2) →
    dTube=d → 128 ≤ d*a → 128 < d*w.re →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    ∀ k : Fin 2, AnalyticAt ℂ
      (fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell z).ofLp k) w := by
  intro θ ε d h₁ h₂ hdEq hA hClear hInt k
  obtain ⟨hwR,hwS⟩ := hC
  have hClosed : w∈closedBall (E tip).chart.tip Q.R := by
    simpa only [mem_closedBall,dist_eq_norm] using hwR.le
  obtain ⟨hArg,hθ⟩ := actual_turn_angular_thresholds_continuousAt C hρ hSmall hClosed hSlit hModel
  let g : ℂ→ℝ := fun z => (F tip z).arg
  let c : ℂ→ℝ := fun z => θ (‖F tip z‖^2)
  let lab : ℂ→Option Bool := fun z => endpointTwoLipAngularRegion tip θ (F tip z)
  have hLab : lab =ᶠ[𝓝 w] fun _ => lab w := by
    have hh (A B : ℂ → ℝ) (hA : ContinuousAt A w) (hB : ContinuousAt B w)
        (hN : A w ≠ B w) : ∀ᶠ v in 𝓝 w, (A v < B v ↔ A w < B w) := by
      rcases lt_or_gt_of_ne hN with hlt|hgt
      · have hev := (hA.sub hB).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hlt))
        exact hev.mono (fun v hv => iff_of_true (sub_neg.mp hv) hlt)
      · have hev := (hB.sub hA).tendsto.eventually (Iio_mem_nhds (sub_neg.mpr hgt))
        exact hev.mono (fun v hv => iff_of_false (not_lt_of_gt (sub_neg.mp hv)) (not_lt_of_gt hgt))
    have hn : ContinuousAt (fun x : ℝ => -x) (c w) := continuous_neg.continuousAt
    have hcn : ContinuousAt (fun v : ℂ => -c v) w := ContinuousAt.comp (f := c) hn hθ
    have h₁' : c w ≠ g w := h₁.symm
    have h₂' : g w ≠ -c w := h₂
    filter_upwards [hh c g hθ hArg h₁',hh g (fun v => -c v) hArg hcn h₂'] with v hv₁ hv₂
    change (if c v < g v then some tip else if g v < -c v then some (!tip) else none) =
      (if c w < g w then some tip else if g w < -c w then some (!tip) else none)
    simp only [hv₁,hv₂]
  have hYev : ∀ᶠ z : ℂ in 𝓝 w,
      if tip then d8ActualStoppedLensSeam E Q true < z.im
      else z.im < d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds hY)
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds hY)
  have hChart := (C.forward w hClosed).1.continuousAt
  have hReve : ∀ᶠ z : ℂ in 𝓝 w, ‖z-(E tip).chart.tip‖ < Q.R :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Iio_mem_nhds hwR)
  have hModev : ∀ᶠ z : ℂ in 𝓝 w, ‖F tip z‖ < Q.S :=
    hChart.norm.tendsto.eventually (Iio_mem_nhds hwS)
  have hDiskEv (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (E t).ρ < ‖z-(E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually (Ioi_mem_nhds (hOut t))
  have hEnds := And.intro HS.graph.left_end HS.graph.right_end
  have hRight (s : ℝ) (hs : s∈Ioo (-b) b) : a < χ s := (HS.graph.graph_value s hs).1
  have hAly := actual_mellin_exterior_fixed_label_H_entry_analyticAt_nonreal_off_source
    (h:=h) (R:=R) (lam:=lam) hq τ hX coef hρ.le hb hu HT HS HS.graph.graph_cont hEnds hRight
    hOff hIm (lab w) ell hdEq hA hClear hInt k
  apply hAly.congr
  filter_upwards [hYev,hReve,hModev,hDiskEv false,hDiskEv true,hLab]
    with z hYz hRz hMz hDzF hDzT hLz
  have hDz (t : Bool) : (E t).ρ ≤ ‖z-(E t).chart.tip‖ := by
    cases t
    · exact hDzF.le
    · exact hDzT.le
  have hCz : d8ActualStoppedEndpointChartRegion E Q F tip z := ⟨hRz,hMz⟩
  rw [d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ coef ell hDz,
      d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hYz hCz]
  change _ = (physicalMellinLensRow (lab z) q p a b u h R lam d ε χ coef ell z ᵥ*
    physicalMellinOuterModelInv a b d χ z) k
  rw [hLz]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_exterior_turn_strict_face_entry_analyticAt
