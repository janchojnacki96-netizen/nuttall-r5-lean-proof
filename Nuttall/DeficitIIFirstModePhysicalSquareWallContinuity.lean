import Nuttall.DeficitIIFirstModeIntegerGaugeFarField
import Nuttall.DeficitIIFirstModeStoppedOuterNoneAnalytic
import Nuttall.DeficitIIFirstModeGrowingSquareDecay

namespace Nuttall.DeficitII

open Complex Set Filter Metric Bornology MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoLocalInfinity

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

/-- Both entire vertical lines of each sufficiently large physical square
are in the outer analytic row, including their real points. The
original rays, located at re=a, are never used as target points. -/
theorem firstModeStoppedH_eventually_continuous_on_square_vertical_lines
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (hu : 0 < u) (hh : 0 < h) (hb₂ : b^2=4*u*h) (hp : (q:ℝ)*lam = (p:ℝ))
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (G.E tip).chart.Z (Z₁ tip)
        (sideSign tip))
    (hρ : 0 < ε^8)
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            G.E G.Q (ε^8) χ bank y-χ y| ≤
              (max (G.Q.c₁/G.Q.m) 1)*ε^8)
    : ∀ᶠ T : ℝ in atTop, ∀ (t : ℝ) (j : Fin 2),
      let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp j
      ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t) := by
  let Λ := max 1 (max (G.Q.V*(2*G.Q.C₁)) (G.Q.c₁/G.Q.m))
  let tag := d8ActualStoppedOuterLensLabel G.E G.Q (ε^8) G.F χ
  let B₀ := Kmax+Λ*ε^8+1
  let B₁ (tip : Bool) := (G.E tip).ρ+‖(G.E tip).chart.tip‖
  have hAct := actual_stopped_outer_activeLabel_infDist_le G.E G.Q G.F F₁ F₂ Z₁ C
    hρ hSmall hAxis hMid
  have hLabelPoint (z : ℂ) (hz : B₀ ≤ ‖z‖) : tag z = none := by
    have hDist : Λ*ε^8+1 ≤ infDist z (curvedCut b χ) := by
      apply (Metric.le_infDist HK.nonempty).2
      intro k hk
      have hkB := (HK.pointwise k hk).2.2
      have hv := norm_add_le (z-k) k
      rw [sub_add_cancel] at hv
      rw [dist_eq_norm]
      linarith only [hz,hkB,hv]
    by_contra hn
    have hh := hAct z hn
    linarith only [hh,hDist]
  have hFar := firstMode_physical_outer_exp_eventually_analytic (R:=R) (ε:=ε) ell
    HS.graph.height_pos hu hh hb₂ hp HS.graph.graph_cont HS.graph.left_end HS.graph.right_end
    (fun y hy => (HS.graph.graph_value y hy).1)
  rw [← Metric.cobounded_eq_cocompact] at hFar
  obtain ⟨r₀,_,hFar⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hFar
  let M := max r₀ (max B₀ (max (B₁ false) (B₁ true)))
  filter_upwards [eventually_gt_atTop M,eventually_gt_atTop (Kmax+1),
    eventually_gt_atTop (|a|+1),eventually_ge_atTop (1:ℝ)] with T hT hCut hRay hPos
  intro t j H
  have hWall (x : ℝ) (hx : |x|=T) : ContinuousAt H (cartPoint x t) := by
    let w := cartPoint x t
    have hn := Complex.abs_re_le_norm w
    change |(cartPoint x t).re| ≤ ‖w‖ at hn
    rw [cartPoint_re,hx] at hn
    have hoff : w ∉ range (physicalMomentPoint a b χ) := by
      rw [physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
      rintro (hKc|hRa)
      · have hk := (HK.pointwise _ hKc).2.2
        linarith only [hCut,hn,hk]
      · have hre : x=a := by
          simpa only [w,cartPoint_re] using hRa.1
        rw [hre] at hx
        linarith only [hx,hRay]
    have hG := hFar (show w ∈ (ball (0:ℂ) r₀)ᶜ by
      rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
      exact ((le_max_left _ _).trans hT.le).trans hn)
    have hBeyond : B₀ < ‖w‖ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hT.trans_le hn)
    have hNear : ∀ᶠ z : ℂ in 𝓝 w, B₀ < ‖z‖ :=
      continuous_norm.continuousAt.tendsto.eventually (Ioi_mem_nhds hBeyond)
    have hLabel : ∀ᶠ z : ℂ in 𝓝 w, tag z=none :=
      hNear.mono fun z hz => hLabelPoint z hz.le
    have hDisk (tip : Bool) : (G.E tip).ρ < ‖w-(G.E tip).chart.tip‖ := by
      have ht₁ : B₁ tip ≤ max (B₁ false) (B₁ true) := by
        cases tip
        · exact le_max_left _ _
        · exact le_max_right _ _
      have ht₂ : B₁ tip ≤ M := ht₁.trans ((le_max_right _ _).trans (le_max_right _ _))
      have ht₃ := ht₂.trans_lt (hT.trans_le hn)
      have hv := norm_add_le (w-(G.E tip).chart.tip) (G.E tip).chart.tip
      rw [sub_add_cancel] at hv
      dsimp [B₁] at ht₃
      linarith only [hv,ht₃]
    exact (firstModeStoppedH_outer_none_analyticAt G HS c ell hI hoff hG hDisk hLabel j).continuousAt
  exact ⟨hWall (-T) (by rw [abs_neg,abs_of_nonneg (by linarith)]),
    hWall T (abs_of_nonneg (by linarith))⟩

/-- Restrict the entire vertical lines to the two walls of the square. -/
theorem firstModeStoppedH_eventually_continuous_on_square_walls
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (hu : 0 < u) (hh : 0 < h) (hb₂ : b^2=4*u*h) (hp : (q:ℝ)*lam = (p:ℝ))
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (G.E tip).chart.Z (Z₁ tip)
        (sideSign tip))
    (hρ : 0 < ε^8)
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            G.E G.Q (ε^8) χ bank y-χ y| ≤
              (max (G.Q.c₁/G.Q.m) 1)*ε^8)
    : ∀ᶠ T : ℝ in atTop, ∀ t ∈ Icc (-T) T, ∀ j : Fin 2,
      let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp j
      ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t) := by
  filter_upwards [firstModeStoppedH_eventually_continuous_on_square_vertical_lines G c ell hu hh hb₂ hp hI F₁ F₂ Z₁ C hρ hSmall hAxis HK HS hMid]
    with T hT
  intro t _ j
  exact hT t j

end
end Nuttall.DeficitII
