import Nuttall.DeficitICauchyActualFixedStopRailClearance
import Nuttall.DeficitILensActualSeamOrder
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Nuttall.DeficitIPhysicalCutClearance

/-! Physical receipts for the stopped seam rails. The original
continuous source has the curved cut and vertical rays as its exact
range. Positive inward axis depth and a nonzero horizontal rail
offset exclude that range. Real-part losses use the actual scaled
margin (or the same physical tube's proved margin). -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open scoped Topology

set_option autoImplicit false

/-- Integrate the checked signed vertical derivative from the actual
tip, including the part before the overlap starts at t₀. -/
theorem LensCommonCollar.Chart.axisHeight_inward_from_tip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ t : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (ht : t ∈ Icc 0 q.S) :
    q.my*t ≤ (-σ)*((Z (-(t : ℂ))).im - A.im) := by
  let g : ℝ → ℝ := fun x => (-σ)*((Z (-(x : ℂ))).im - A.im)
  have hp {x : ℝ} (hx : x ∈ Icc 0 q.S) :
      -(x : ℂ) ∈ closedBall (0 : ℂ) q.S := by
    simpa only [mem_closedBall, dist_zero_right, norm_neg, Complex.norm_of_nonneg hx.1] using hx.2
  have hG (x : ℝ) (hx : x ∈ Icc 0 q.S) :
      HasDerivAt g (σ*(Z₁ (-(x : ℂ))).im) x := by
    have hR : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 x := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
    have H := (D.inverse _ (hp hx)).1.comp x hR.neg
    have Hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x H
    have Hs : HasDerivAt (fun z : ℝ => (Z (-(z : ℂ))).im)
        (-(Z₁ (-(x : ℂ))).im) x := by
      simpa only [Function.comp_def, Complex.imCLM_apply, Pi.neg_apply,
        mul_neg, mul_one, Complex.neg_im] using Hi
    simpa only [g, neg_mul_neg] using (Hs.sub_const A.im).const_mul (-σ)
  have h0 : (0 : ℝ) ∈ Icc 0 q.S :=
    ⟨le_rfl, (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)).le⟩
  have hMin (x : ℝ) (hx : x ∈ interior (Icc 0 q.S)) : q.my ≤ deriv g x := by
    have h : x ∈ Icc 0 q.S := interior_subset hx
    rw [(hG x h).deriv]
    exact D.vertical (hp h)
  have H := (convex_Icc (0 : ℝ) q.S).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    hMin 0 h0 t ht ht.1
  have hZero : g 0 = 0 := by simp [g, D.zero]
  simpa only [sub_zero, hZero] using H

theorem LensCommonCollar.Chart.axisHeights_mem_physical_interior
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool} {b y : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    (hTip : A.im = sideSign tip*b) (hDepth : q.V*q.S ≤ b)
    (hy : y ∈ axisHeights q Z) : y ∈ Ioo (-b) b := by
  have hb : 0 < b := (mul_pos q.V_pos (q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S))).trans_le hDepth
  have hAbs := abs_lt.mp ((D.axisHeight_lt_full_depth hy).trans_le hDepth)
  obtain ⟨t, ht, rfl⟩ := hy
  have ht₀ : 0 < t := q.t₀_pos.trans_le ht.1
  have hIn := (mul_pos q.my_pos ht₀).trans_le
    (D.axisHeight_inward_from_tip ⟨ht₀.le, ht.2.trans q.t₁_lt_S.le⟩)
  cases tip
  · norm_num [sideSign] at hTip hIn
    exact ⟨by linarith only [hTip, hIn], by linarith only [hTip, hAbs.2, hb]⟩
  · norm_num [sideSign] at hTip hIn
    exact ⟨by linarith only [hTip, hAbs.1, hb], by linarith only [hTip, hIn]⟩

/-- A rail point at an interior height, displaced from χ by a nonzero
real amount, cannot lie on the literal original physical source. -/
theorem d8Interior_graph_rail_off_original_source
    {a b y e : ℝ} {χ g : ℝ → ℝ}
    (hEnds : χ (-b)=a ∧ χ b=a) (hy : y ∈ Ioo (-b) b)
    (he : e ≠ 0) (hRail : g y = χ y + e) :
    graphPoint g y ∉ range (physicalMomentPoint a b χ) := by
  let w := graphPoint g y
  have hwR : w.re = χ y + e := by simp [w, graphPoint, hRail, Complex.mul_re]
  have hwI : w.im = y := by simp [w, graphPoint, Complex.mul_im]
  change w ∉ range (physicalMomentPoint a b χ)
  rw [physicalMomentPoint_range_eq hEnds]
  intro hw
  rcases hw with hK | hR
  · change w.im ∈ Icc (-b) b ∧ w.re = χ w.im at hK
    have H := hK.2
    rw [hwR, hwI] at H
    exact he (by linarith only [H])
  · change w.re = a ∧ (w.im ≤ -b ∨ b ≤ w.im) at hR
    have H := hR.2
    rw [hwI] at H
    exact H.elim (not_le_of_gt hy.1) (not_le_of_gt hy.2)

/-- From an actual chart, exact attained height, and signed rail
level, get both the original-source exclusion and the precise
unscaled real-part lower bound at the literal graph point. -/
theorem d8ActualAxis_graph_rail_point_receipts
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    {a b ρ y e : ℝ} {χ g : ℝ → ℝ} (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    (hTip : A.im = sideSign tip*b) (hDepth : q.V*q.S ≤ b)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ t ∈ Ioo (-b) b, a < χ t)
    (hy : y ∈ axisHeights q Z) (hρ : 0 < ρ)
    (he : e ∈ Icc (-q.η) q.η) (hRail : g y = χ y + e)
    (hLevel : |signedHeight F χ (-sideSign tip) y e| = q.c₁*ρ) :
    y ∈ Ioo (-b) b ∧ |e| ≤ q.c₁*ρ/q.m ∧
      graphPoint g y ∉ range (physicalMomentPoint a b χ) ∧
      a - q.c₁*ρ/q.m ≤ (graphPoint g y).re := by
  have hI := D.axisHeights_mem_physical_interior hTip hDepth hy
  have B := D.horizontalStrip_of_axis χ hχ
  let s := signedHeight F χ (-sideSign tip) y
  have hS₀ : s 0 = 0 := by simp [s, signedHeight, B.zero_height y hy]
  have hZero : (0 : ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le, q.η_pos.le⟩
  have H := (horizontalStrip_signedHeight_margin B hy hZero he).1
  change q.m * |e-0| ≤ |s e-s 0| at H
  have hL : |s e| = q.c₁*ρ := hLevel
  simp only [hS₀, sub_zero, hL] at H
  have heB : |e| ≤ q.c₁*ρ/q.m :=
    (le_div_iff₀ q.m_pos).mpr (by simpa only [mul_comm] using H)
  have he₀ : e ≠ 0 := by
    intro heq
    rw [heq, hS₀, abs_zero] at hL
    exact (mul_pos q.c₁_pos hρ).ne hL
  refine ⟨hI, heB, d8Interior_graph_rail_off_original_source hEnds hI he₀ hRail, ?_⟩
  have hwR : (graphPoint g y).re = χ y + e := by simp [graphPoint, hRail, Complex.mul_re]
  rw [hwR]
  linarith only [hRight _ hI, (abs_le.mp heB).1]

/-- Scale the same physical point. The literal remaining budget may
come directly from the numerical estimates; no independent d is
silently substituted. -/
theorem d8ActualAxis_rail_scaled_clearance_of_budget
    {q : Scales} {a d ρ P : ℝ} {w : ℂ} (hd : 0 ≤ d)
    (hRe : a - q.c₁*ρ/q.m ≤ w.re)
    (hBudget : P ≤ d*(a - q.c₁*ρ/q.m)) : P ≤ d*w.re :=
  hBudget.trans (mul_le_mul_of_nonneg_left hRe hd)

/-- The same physical tube supplies that budget whenever its already
chosen radius coefficient covers the chart's actual offset loss.
The comparison of coefficients is explicit. -/
theorem d8ActualAxis_rail_scaled_clearance_of_tube
    {q : Scales} {a δ Kmax d ρ M P : ℝ} {K : Set ℂ} {w : ℂ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M P K)
    (hd : 0 ≤ d) (hρ : 0 ≤ ρ) (hRatio : q.c₁ ≤ (M+1)*q.m)
    (hRe : a - q.c₁*ρ/q.m ≤ w.re) : P < d*w.re := by
  have hh : q.c₁*ρ/q.m ≤ (M+1)*ρ := (div_le_iff₀ q.m_pos).mpr
    (calc
      _ ≤ ((M+1)*q.m)*ρ := mul_le_mul_of_nonneg_right hRatio hρ
      _ = ((M+1)*ρ)*q.m := by ring)
  have H : a - (M+1)*ρ ≤ w.re := (sub_le_sub_left hh a).trans hRe
  exact HT.tube_disk_margin.trans_le (mul_le_mul_of_nonneg_left H hd)

end Nuttall.DeficitI
