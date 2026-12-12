import Nuttall.DeficitICauchyHorizontalLevelAbscissa
import Nuttall.DeficitICauchyCommonChartGraphJet
import Nuttall.DeficitICauchyJoinedBlendJetCaps
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! The actual old horizontal bank is the height inverse of its chart
model line. The central graph has the same local regularity at level
zero in the interior of the common height band. -/

noncomputable section

open Complex Metric Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

namespace Nuttall.DeficitI

def d8ActualOldHorizontalBank (q : Scales) (Z : ℂ → ℂ) (tipUpper right : Bool) (ρ : ℝ) : ℝ → ℝ :=
  d8HorizontalLevelAbscissa q Z (lensHeight (q.c₁*ρ) (endpointLensUpper tipUpper right))

/-- There is strict physical forward-disk room, not only membership in
the corresponding closed disk. Its source is the same fixed axis band. -/
private theorem d8Chart_strip_mem_ball
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t d : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ)
    (ht : t ∈ Icc q.t₀ q.t₁) (hd : d ∈ Icc (-q.η) q.η) :
    Z (-(t : ℂ))+(d : ℂ) ∈ ball A q.R := by
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have ht₀ : 0 ≤ t := q.t₀_pos.le.trans ht.1
  have htS : -(t : ℂ) ∈ closedBall (0 : ℂ) q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht₀] using
      ht.2.trans q.t₁_lt_S.le
  have H := D.distortion 0 (mem_closedBall_self hS.le) (-(t : ℂ)) htS
  rw [D.zero,sub_zero,norm_neg,Complex.norm_of_nonneg ht₀] at H
  have hη : q.η ≤ (q.R-q.V*q.t₁)/2 := min_le_left _ _
  rw [mem_ball,dist_eq_norm]
  calc
    _ = ‖(Z (-(t : ℂ))-A)+(d : ℂ)‖ := by congr 1 <;> ring
    _ ≤ ‖Z (-(t : ℂ))-A‖+|d| := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_add_le (Z (-(t : ℂ))-A) (d : ℂ)
    _ ≤ q.V*q.t₁+q.η :=
      add_le_add (H.trans (mul_le_mul_of_nonneg_left ht.2 q.V_pos.le)) (abs_le.mpr hd)
    _ < q.R := by linarith only [hη,q.physical_clearance]

private theorem d8Chart_graphJet_of_analytic
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t d ℓ : ℝ} {x : ℝ → ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ)
    (ht : t ∈ Icc q.t₀ q.t₁) (hd : d ∈ Icc (-q.η) q.η) :
    let y := (Z (-(t : ℂ))).im
    graphPoint x y = Z (-(t : ℂ))+(d : ℂ) →
    AnalyticAt ℝ x y →
    ((fun z => (F (graphPoint x z)).im) =ᶠ[𝓝 y] fun _ => ℓ) →
    D8RealJetBoundAt x (deriv x) (deriv (deriv x) y) y
      (q.U/q.m) (q.K*(1+(q.U/q.m)^2)/q.m) := by
  intro y hw hx hLevel
  have hDeriv : ∀ᶠ z in 𝓝 y, HasDerivAt x (deriv x z) z :=
    hx.eventually_analyticAt.mono fun _ ha => ha.differentiableAt.hasDerivAt
  have hDD : HasDerivAt (deriv x) (deriv (deriv x) y) y := hx.deriv.differentiableAt.hasDerivAt
  have hGraph : ContinuousAt (graphPoint x) y := by
    change ContinuousAt (fun z : ℝ => ((x z : ℝ) : ℂ)+(z : ℂ)*Complex.I) y
    exact (Complex.continuous_ofReal.continuousAt.comp hx.continuousAt).add
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have hBall : graphPoint x y ∈ ball A q.R := hw.symm ▸ d8Chart_strip_mem_ball D ht hd
  have hNear : ∀ᶠ z in 𝓝 y, graphPoint x z ∈ closedBall A q.R :=
    (hGraph.tendsto.eventually (isOpen_ball.mem_nhds hBall)).mono fun _ hz => ball_subset_closedBall hz
  have H := d8ChartHeightGraph_levelJet_bounds D ht hd hw (hDeriv.and hNear) hDD hLevel
  exact ⟨hDeriv,hDD,H.2.2.2.1,H.2.2.2.2⟩

/-- The literal old horizontal bank has both local jets on the true
common axis range, with the same constants for either bank. This does
not require differentiability of an unspecified graph extension. -/
theorem d8ActualOldHorizontalBank_graphJet
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tipUpper : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tipUpper)) {χ : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ t : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (ht : t ∈ Icc q.t₀ q.t₁) (right : Bool) :
    let y := (Z (-(t : ℂ))).im
    let x := d8ActualOldHorizontalBank q Z tipUpper right ρ
    graphPoint x y ∈ horizontalImage q Z tipUpper right ρ ∧
      D8RealJetBoundAt x (deriv x) (deriv (deriv x) y) y
        (q.U/q.m) (q.K*(1+(q.U/q.m)^2)/q.m) := by
  intro y x
  let ℓ := lensHeight (q.c₁*ρ) (endpointLensUpper tipUpper right)
  let w₀ := Z (-(t : ℂ))
  have hy : y ∈ axisHeights q Z := ⟨t,ht,rfl⟩
  have hMatch := D.unique_level_matches_endpoint χ hχ ht hρ right
  obtain ⟨d,hd,_⟩ := hMatch.1
  have hd' : d ∈ Icc (-q.η) q.η ∧
      (F (w₀+(d : ℂ))).im = (-sideSign tipUpper)*(sideSign right*(q.c₁*ρ)) := hd
  have hHeight : horizontalHeight F χ y d = (-sideSign tipUpper)*(sideSign right*(q.c₁*ρ)) := by
    unfold horizontalHeight shiftedPoint
    rw [show graphPoint χ y = w₀ from hχ t ht]
    exact hd'.2
  have hb := (horizontal_offset_existsUnique (D.horizontalStrip_of_axis χ hχ)
    hy hρ.1 q.c₁_pos (q.width_of_rho hρ).le right).2 d hd'.1 hHeight
  have hSmall : |d| ≤ q.c₁*ρ/q.m := hb.2.2.trans_le hb.2.1
  let W := w₀+(d : ℂ)
  let z := F W
  have hRange : z.re < 0 ∧ ‖z‖ ∈ Icc q.lower q.upper ∧ z ∈ closedBall (0 : ℂ) q.S :=
    D.level_chart_range ht hρ hd'.1 hSmall
  have hZ : Z z = W := D.left W (D.strip_mem ht hd'.1) hRange.2.2
  have hUpper : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hzBall : z ∈ ball (0 : ℂ) q.S := by
    rw [mem_ball,dist_zero_right]
    exact hRange.2.1.2.trans_lt hUpper
  have hzIm : z.im = ℓ := hd'.2.trans (endpointLensUpper_height tipUpper right (q.c₁*ρ)).symm
  have hzLine : d8HorizontalModel ℓ z.re = z := by
    apply Complex.ext <;> simp [d8HorizontalModel,Complex.mul_im,Complex.mul_re,hzIm]
  have hzMem : z.re ∈ d8HorizontalModelZone q ℓ := by
    change d8HorizontalModel ℓ z.re ∈ ball (0 : ℂ) q.S
    rwa [hzLine]
  have hYE : d8HorizontalModelHeight Z ℓ z.re = y := by
    simp [d8HorizontalModelHeight,hzLine,hZ,W,w₀,y,Complex.add_im]
  have H := d8HorizontalLevelAbscissa_local D hzMem
  change AnalyticAt ℝ x (d8HorizontalModelHeight Z ℓ z.re) ∧
    graphPoint x (d8HorizontalModelHeight Z ℓ z.re) = Z (d8HorizontalModel ℓ z.re) ∧
    ((fun t => (F (graphPoint x t)).im) =ᶠ[𝓝 (d8HorizontalModelHeight Z ℓ z.re)] fun _ => ℓ) at H
  rw [hYE,hzLine,hZ] at H
  have hxImg : graphPoint x y ∈ horizontalImage q Z tipUpper right ρ := by
    rw [H.2.1]
    exact physical_mem_lensHorizontal tipUpper right hZ hRange.1.le hd'.2 hRange.2.1
  exact ⟨hxImg,d8Chart_graphJet_of_analytic D ht hd'.1 H.2.1 H.1 H.2.2⟩

end Nuttall.DeficitI
