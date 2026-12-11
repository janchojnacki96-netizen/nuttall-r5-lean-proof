import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensGlobalBlend
import Mathlib.Tactic

/-! Recover the actual radial clipping coordinate of a physical
height seam from the existing singleton common-collar match. -/
namespace Nuttall.DeficitI.LensCommonCollar

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.LensGlobalBlend

noncomputable section

set_option autoImplicit false

/-- The signed physical level already selected by the collar
determines one model radial stop. This is not another choice of
offset, chart, height, or branch. -/
theorem Chart.exact_radial_stop_at_axis_height
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) (χ : ℝ→ℝ)
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ y d : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (hSmall : 2*q.c₁≤q.C₁)
    (hy : y∈axisHeights q Z) (right : Bool)
    (hd : d∈Icc (-q.η) q.η)
    (hLevel : (F (shiftedPoint χ y d)).im =
      (-sideSign tip)*(sideSign right*(q.c₁*ρ))) :
    ∃! r : ℝ, r∈Icc q.lower q.upper ∧ 2*(q.C₁*ρ)≤r ∧
      Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) r)=shiftedPoint χ y d := by
  obtain ⟨t,ht,rfl⟩ := hy
  let w₀ := Z (-(t:ℂ))
  let m := q.c₁*ρ
  let upper := endpointLensUpper tip right
  have hW : shiftedPoint χ w₀.im d = w₀+(d:ℂ) := by
    unfold shiftedPoint
    rw [show graphPoint χ w₀.im=w₀ from hχ t ht]
  have hP : (F (w₀+(d:ℂ))).im=(-sideSign tip)*(sideSign right*(q.c₁*ρ)) := by
    rwa [←hW]
  have hMatch := D.unique_level_matches_endpoint χ hχ ht hρ right
  have hSingleton := hMatch.2.2 d ⟨hd,hP⟩
  have hMem : w₀+(d:ℂ)∈horizontalImage q Z tip right ρ := by
    have h : w₀+(d:ℂ) ∈
        {w : ℂ | w∈horizontalImage q Z tip right ρ ∧ w.im=w₀.im} := by
      rw [hSingleton]
      exact Set.mem_singleton _
    exact h.1
  obtain ⟨r,hr,hR⟩ := hMem
  have hR' : Z (lensHorizontal m upper r)=shiftedPoint χ w₀.im d := hR.trans hW.symm
  have hC : 0<q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hNorm (r : ℝ) (hr : r∈Icc q.lower q.upper) : ‖lensHorizontal m upper r‖=r := by
    have hRad := hMatch.2.1.trans hr.1
    have hr₀ : 0≤r := (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg hC.le hρ.1.le)).trans hRad
    rw [←(lensTransition_right_value_D ρ q.c₁ q.C₁ r upper hρ.1 q.c₁_pos hC hSmall hRad).1]
    exact lensPoint_norm r upper _ hr₀
  have hBall (r : ℝ) (hr : r∈Icc q.lower q.upper) :
      lensHorizontal m upper r∈closedBall (0:ℂ) q.S := by
    have hqS : q.upper≤q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
    rw [mem_closedBall,dist_zero_right,hNorm r hr]
    exact hr.2.trans hqS
  refine ⟨r,⟨hr,hMatch.2.1.trans hr.1,hR'⟩,?_⟩
  rintro u ⟨hu,_,hU⟩
  have H := congrArg F (hU.trans hR'.symm)
  rw [D.right _ (hBall u hu),D.right _ (hBall r hr)] at H
  exact (hNorm u hu).symm.trans ((congrArg norm H).trans (hNorm r hr))

/-- At a seam where the blend has exactly its physical level-graph
value, the recovered radial stop is also the literal endpoint of
the joined horizontal graph. -/
theorem Chart.realized_stop_of_exact_join
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) (χ : ℝ→ℝ)
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ y d l r a width : ℝ} {x : ℝ→ℝ}
    (hρ : ρ∈Ioc 0 q.ρmax) (hSmall : 2*q.c₁≤q.C₁)
    (hy : y∈axisHeights q Z) (right : Bool)
    (hd : d∈Icc (-q.η) q.η)
    (hLevel : (F (shiftedPoint χ y d)).im =
      (-sideSign tip)*(sideSign right*(q.c₁*ρ)))
    (hWidth : 0<width) (hBlend : a<r) (hSeam : y≤a) (hx : x y=χ y+d) :
    ∃! stop : ℝ, stop∈Icc q.lower q.upper ∧ 2*(q.C₁*ρ)≤stop ∧
      Z (lensHorizontal (q.c₁*ρ) (endpointLensUpper tip right) stop) =
        graphPoint (joinedPhysical l r a width ρ right χ x) y := by
  have hPt : graphPoint (joinedPhysical l r a width ρ right χ x) y=shiftedPoint χ y d := by
    have hJ := joinedPhysical_eq_left (l:=l) (r:=r) (ρ:=ρ) (χ:=χ) (x:=x)
      right hWidth hBlend hSeam
    apply Complex.ext
    · simp [graphPoint,shiftedPoint,hJ,hx,Complex.add_re]
    · simp [graphPoint,shiftedPoint,Complex.add_im]
  rw [hPt]
  exact D.exact_radial_stop_at_axis_height χ hχ hρ hSmall hy right hd hLevel

end

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.exact_radial_stop_at_axis_height
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.realized_stop_of_exact_join

end Nuttall.DeficitI.LensCommonCollar
