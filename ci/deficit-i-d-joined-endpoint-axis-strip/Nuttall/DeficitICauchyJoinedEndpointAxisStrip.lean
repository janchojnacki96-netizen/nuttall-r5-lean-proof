import Nuttall.DeficitICauchyJoinedEndpointStripLabels
import Nuttall.DeficitILensCommonCollar

/-! The exact C common collar supplies both horizontal levels
on a genuine interval of axis heights. The old joined rails are
admitted where their literal inverse-model images reach the same
height window. The latter is not inferred for arbitrary graphs. -/

noncomputable section

namespace Nuttall.DeficitI.LensCommonCollar

open Complex Metric Set Filter
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology

set_option autoImplicit false

theorem Scales.transition_radius_strict (q : Scales)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    2*(q.C₁*ρ) < q.lower := by
  have H := (le_div_iff₀ (show 0 < 4*(q.C₁+1) by positivity [q.C₁_nonneg])).1
    (hρ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  unfold Scales.lower
  nlinarith only [H,hρ.1]

/-- The certified axis image really has an ordinary open height
interval, independently of the choice of any joined rails. -/
theorem Chart.axis_strip_has_interior
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) :
    ∃ y : ℝ, y∈interior (axisHeights q Z) := by
  let y₀ := (Z (-(q.t₀:ℂ))).im
  let y₁ := (Z (-(q.t₁:ℂ))).im
  have h₀ : q.t₀∈Icc q.t₀ q.t₁ := ⟨le_rfl,q.t₀_lt_t₁.le⟩
  have h₁ : q.t₁∈Icc q.t₀ q.t₁ := ⟨q.t₀_lt_t₁.le,le_rfl⟩
  have hi := D.axisHeight_increment h₀ h₁ q.t₀_lt_t₁.le
  have hp := mul_pos q.my_pos (sub_pos.mpr q.t₀_lt_t₁)
  rw [D.axisHeights_eq_uIcc]
  change ∃ y : ℝ, y∈interior (uIcc y₀ y₁)
  refine ⟨(y₀+y₁)/2,?_⟩
  change q.my*(q.t₁-q.t₀) ≤ -σ*(y₁-y₀) at hi
  rcases D.sign with e | e
  · rw [e] at hi
    have hm : y₁<y₀ := by linarith only [hp,hi]
    rw [uIcc_of_ge hm.le,interior_Icc]
    exact ⟨by linarith only [hm],by linarith only [hm]⟩
  · rw [e] at hi
    have hm : y₀<y₁ := by linarith only [hp,hi]
    rw [uIcc_of_le hm.le,interior_Icc]
    exact ⟨by linarith only [hm],by linarith only [hm]⟩

set_option maxHeartbeats 1200000 in
/-- At each actual common axis height both canonical lip rails
are determined in the same chart. Every offset between them has
strict left-half and post-turn radial clearance. -/
theorem Chart.canonical_level_pair_on_axis_strip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) (χ : ℝ→ℝ)
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ y : ℝ} (hρ : ρ∈Ioc 0 q.ρmax) (hy : y∈axisHeights q Z) :
    ∃ a b : ℝ, a∈Icc (-q.η) q.η ∧ b∈Icc (-q.η) q.η ∧ a<0 ∧ 0<b ∧
      signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ) ∧
      signedHeight F χ (-sideSign tip) y b = q.c₁*ρ ∧
      (∀ w∈horizontalImage q Z tip false ρ, w.im=y → w=shiftedPoint χ y a) ∧
      (∀ w∈horizontalImage q Z tip true ρ, w.im=y → w=shiftedPoint χ y b) ∧
      ∀ e∈Icc a b,
        (F (shiftedPoint χ y e)).re<0 ∧
        2*(q.C₁*ρ)<‖F (shiftedPoint χ y e)‖ := by
  rcases hy with ⟨t,ht,rfl⟩
  let w₀ := Z (-(t:ℂ))
  let μ := q.c₁*ρ
  have hY : w₀.im∈axisHeights q Z := ⟨t,ht,rfl⟩
  have B := D.horizontalStrip_of_axis χ hχ
  obtain ⟨⟨a,ha,_⟩,hAb⟩ := horizontal_offset_existsUnique B hY hρ.1 q.c₁_pos
    (q.width_of_rho hρ).le false
  obtain ⟨⟨b,hb,_⟩,hBb⟩ := horizontal_offset_existsUnique B hY hρ.1 q.c₁_pos
    (q.width_of_rho hρ).le true
  have hAb := hAb a ha.1 ha.2
  have hBb := hBb b hb.1 hb.2
  have hμ : 0<μ := mul_pos q.c₁_pos hρ.1
  have hM : 0<q.M := q.m_pos.trans_le B.hmM
  have haNeg : a<0 := by
    have h : μ/q.M ≤ -a := by simpa [μ,sideSign] using hAb.1
    linarith only [h,div_pos hμ hM]
  have hbPos : 0<b := by
    have h : μ/q.M ≤ b := by simpa [μ,sideSign] using hBb.1
    exact (div_pos hμ hM).trans_le h
  have hCart (e : ℝ) : shiftedPoint χ w₀.im e=w₀+(e:ℂ) := by
    unfold shiftedPoint
    rw [show graphPoint χ w₀.im=w₀ from hχ t ht]
  have hLevelA : signedHeight F χ (-sideSign tip) w₀.im a= -μ := by
    unfold signedHeight
    rw [ha.2]
    cases tip <;> simp [μ,sideSign]
  have hLevelB : signedHeight F χ (-sideSign tip) w₀.im b=μ := by
    unfold signedHeight
    rw [hb.2]
    cases tip <;> simp [μ,sideSign]
  have hUniq (right : Bool) (e : ℝ) (he : e∈Icc (-q.η) q.η)
      (hLevel : horizontalHeight F χ w₀.im e=(-sideSign tip)*(sideSign right*μ))
      (w : ℂ) (hw : w∈horizontalImage q Z tip right ρ) (hwy : w.im=w₀.im) :
      w=shiftedPoint χ w₀.im e := by
    have hLev : (F (w₀+(e:ℂ))).im=(-sideSign tip)*(sideSign right*μ) := by
      simpa only [horizontalHeight,hCart] using hLevel
    have h := (D.unique_level_matches_endpoint χ hχ ht hρ right).2.2 e ⟨he,hLev⟩
    have hw₀ : w∈{z : ℂ | z∈horizontalImage q Z tip right ρ ∧ z.im=w₀.im} := ⟨hw,hwy⟩
    rw [h] at hw₀
    exact (mem_singleton_iff.mp hw₀).trans (hCart e).symm
  refine ⟨a,b,ha.1,hb.1,haNeg,hbPos,hLevelA,hLevelB,
    hUniq false a ha.1 ha.2,hUniq true b hb.1 hb.2,?_⟩
  intro e he
  have he' : e∈Icc (-q.η) q.η := ⟨ha.1.1.trans he.1,he.2.trans hb.1.2⟩
  have habs : |a|≤μ/q.m := hAb.2.2.trans_le hAb.2.1
  have hbabs : |b|≤μ/q.m := hBb.2.2.trans_le hBb.2.1
  have heabs : |e|≤μ/q.m :=
    abs_le.mpr ⟨(abs_le.mp habs).1.trans he.1,he.2.trans (abs_le.mp hbabs).2⟩
  have H := D.level_chart_range ht hρ he' heabs
  rw [hCart]
  have hRad : q.lower ≤ ‖F (w₀ + (e:ℂ))‖ := H.2.1.1
  exact ⟨H.1, (q.transition_radius_strict hρ).trans_le hRad⟩

set_option maxHeartbeats 1200000 in
/-- Admission of previously chosen literal joined rails near the old
join height. Both old inverse-height carriers must be known to
reach this same neighbourhood; equality at only one height or
existence of two independent rails does not suffice. -/
theorem Chart.joined_rails_eventually_admit_axis_strip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip)) (χ xLeft xRight : ℝ→ℝ)
    (hχ : ∀ t∈Icc q.t₀ q.t₁, graphPoint χ (Z (-(t:ℂ))).im=Z (-(t:ℂ)))
    {ρ lo hi mid width : ℝ} (hρ : ρ∈Ioc 0 q.ρmax)
    (hWidth : 0 < width) (hLo : lo < mid) (hHi : mid + width < hi)
    (hInt : lo∈interior (axisHeights q Z))
    (hOldLeft : ∀ᶠ y in 𝓝 lo, graphPoint xLeft y∈horizontalImage q Z tip false ρ)
    (hOldRight : ∀ᶠ y in 𝓝 lo, graphPoint xRight y∈horizontalImage q Z tip true ρ) :
    ∀ᶠ y in 𝓝 lo, y∈axisHeights q Z ∧
      ∃ a b : ℝ, a∈Icc (-q.η) q.η ∧ b∈Icc (-q.η) q.η ∧ a<0 ∧ 0<b ∧
        joinedPhysical lo hi mid width ρ false χ xLeft y=χ y+a ∧
        joinedPhysical lo hi mid width ρ true χ xRight y=χ y+b ∧
        signedHeight F χ (-sideSign tip) y a= -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign tip) y b=q.c₁*ρ ∧
        ∀ e∈Icc a b,
          (F (shiftedPoint χ y e)).re<0 ∧
          2*(q.C₁*ρ)<‖F (shiftedPoint χ y e)‖ := by
  have hY : axisHeights q Z ∈ 𝓝 lo := mem_interior_iff_mem_nhds.mp hInt
  have hL := (joinedPhysical_eventuallyEq_joins (ρ:=ρ) (χ:=χ) (x:=xLeft)
    false hWidth hLo hHi).1
  have hR := (joinedPhysical_eventuallyEq_joins (ρ:=ρ) (χ:=χ) (x:=xRight)
    true hWidth hLo hHi).1
  filter_upwards [hY,hL,hR,hOldLeft,hOldRight] with y hy hl hr hOL hOR
  obtain ⟨a,b,ha,hb,haNeg,hbPos,hA,hB,hUA,hUB,hGuards⟩ :=
    D.canonical_level_pair_on_axis_strip χ hχ hρ hy
  have hAL := hUA (graphPoint xLeft y) hOL (by simp [graphPoint,Complex.mul_im])
  have hBR := hUB (graphPoint xRight y) hOR (by simp [graphPoint,Complex.mul_im])
  have haEq : xLeft y=χ y+a := by
    simpa [graphPoint,shiftedPoint,Complex.mul_re] using congrArg Complex.re hAL
  have hbEq : xRight y=χ y+b := by
    simpa [graphPoint,shiftedPoint,Complex.mul_re] using congrArg Complex.re hBR
  exact ⟨hy,a,b,ha,hb,haNeg,hbPos,hl.trans haEq,hr.trans hbEq,hA,hB,hGuards⟩

end Nuttall.DeficitI.LensCommonCollar
