import Nuttall.DeficitIIFirstModePhysicalSeamSelectors
import Nuttall.DeficitIIFirstModeExteriorKLabels

namespace Nuttall.DeficitII
open Nuttall.DeficitI LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap
open Complex Set Filter TruncatedDeformation CurvedQuarterRoot
open scoped Topology
noncomputable section

/-- At a physical splice on the old cut the actual selector has the
same two bank labels as in the middle, even as the height crosses the
splice. No assertion is made for offsets on the cut or either rail. -/
theorem firstMode_exterior_K_seam_outer_labels
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    {a b ρ y : ℝ} {χ : ℝ → ℝ} (tip : Bool)
    (hAt : y = d8ActualStoppedLensSeam stop.E stop.Q tip)
    (C : ∀ t : Bool, Chart stop.Q (stop.E t).chart.tip (stop.F t) (F₁ t) (F₂ t)
      (stop.E t).chart.Z (Z₁ t) (sideSign t))
    (hAxis : ∀ t : Bool, ∀ v ∈ Icc stop.Q.t₀ stop.Q.t₁,
      graphPoint χ ((stop.E t).chart.Z (-(v:ℂ))).im = (stop.E t).chart.Z (-(v:ℂ)))
    (hρ : ρ ∈ Ioc 0 stop.Q.ρmax) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ρ)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ρ)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ρ))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false < d8ActualStoppedLensSeam stop.E stop.Q true) :
    let k := cartPoint (χ y) y
    let g := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    let label := d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ
    ContinuousAt (g false) y → ContinuousAt (g true) y →
    g false y < χ y → χ y < g true y →
    (∀ᶠ z in 𝓝[betweenCuts a b χ] k, label z = some true) ∧
    (∀ᶠ z in 𝓝[rightPatch a b χ] k, label z = some false) := by
  intro k g label hCG₀ hCG₁ hG₀ hG₁
  have hAtIm : k.im = y := cartPoint_im _ _
  have hAtRe : k.re = χ y := cartPoint_re _ _
  have hi : Tendsto Complex.im (𝓝 k) (𝓝 y) := hAtIm ▸ Complex.continuous_im.continuousAt
  have hr : Tendsto Complex.re (𝓝 k) (𝓝 (χ y)) := hAtRe ▸ Complex.continuous_re.continuousAt
  have hh : ∀ᶠ v in 𝓝 y, ∃ l r : ℝ, l<0 ∧ 0<r ∧ g false v=χ v+l ∧ g true v=χ v+r ∧
      ∀ e : ℝ, e≠l → e≠0 → e≠r → let z := shiftedPoint χ v e
        label z = openedGraphLipRegion (g false) (g true) χ z := by
    rw [hAt]
    cases tip
    · exact firstMode_lowerSeam_outerLabel_eq_middle stop.E stop.Q stop.F F₁ F₂ Z₁ χ
        (C false) (hAxis false) hρ hSmall hTiny hOffset hOrder
    · exact firstMode_upperSeam_outerLabel_eq_middle stop.E stop.Q stop.F F₁ F₂ Z₁ χ
        (C true) (hAxis true) hρ hSmall hTiny hOffset hCentral hOrder
  have hgL := (hCG₀.tendsto.comp hi).eventually_lt hr hG₀
  have hgR := hr.eventually_lt (hCG₁.tendsto.comp hi) hG₁
  have hSel : ∀ᶠ z in 𝓝 k, g false z.im < z.re ∧ z.re < g true z.im ∧
      (z.re ≠ χ z.im → label z = openedGraphLipRegion (g false) (g true) χ z) := by
    filter_upwards [hi.eventually hh,hgL,hgR] with z hz hL hR
    change g false z.im < z.re at hL
    change z.re < g true z.im at hR
    refine ⟨hL,hR,?_⟩
    intro hn
    obtain ⟨l,r,_,_,hl,hr',he⟩ := hz
    let e := z.re - χ z.im
    have eL : e ≠ l := by dsimp [e]; linarith only [hL,hl]
    have eR : e ≠ r := by dsimp [e]; linarith only [hR,hr']
    have e0 : e ≠ 0 := sub_ne_zero.mpr hn
    have eq : shiftedPoint χ z.im e = z := by
      apply Complex.ext
      · simp [shiftedPoint,graphPoint,Complex.add_re,Complex.mul_re,e]
      · simp [shiftedPoint,graphPoint,Complex.add_im,Complex.mul_im,e]
    simpa only [eq] using he e eL e0 eR
  constructor
  · filter_upwards [hSel.filter_mono (show 𝓝[betweenCuts a b χ] k ≤ 𝓝 k from nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with z hz hs
    rw [hz.2.2 (ne_of_lt hs.2.2)]
    simp only [openedGraphLipRegion,if_neg (not_or.mpr
      ⟨not_lt_of_gt hz.1,not_lt_of_gt hz.2.1⟩),if_pos hs.2.2]
  · filter_upwards [hSel.filter_mono (show 𝓝[rightPatch a b χ] k ≤ 𝓝 k from nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with z hz hs
    rw [hz.2.2 (ne_of_gt hs.2.2)]
    simp only [openedGraphLipRegion,if_neg (not_or.mpr
      ⟨not_lt_of_gt hz.1,not_lt_of_gt hz.2.1⟩),if_neg (not_lt_of_gt hs.2.2),if_pos hs.2.2]

end
end Nuttall.DeficitII
