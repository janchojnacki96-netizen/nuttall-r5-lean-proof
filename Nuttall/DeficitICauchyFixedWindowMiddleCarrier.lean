import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyConjugateUpperBanks
import Nuttall.DeficitILensActualSeamOrder

/-! The middle carrier of one actual opened lip. The two guarded
splices use original physical height, with the central translate
filled in between their true edge heights. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend Nuttall.DeficitI.LensEndpointAngles

namespace Nuttall.DeficitI

/-- The middle profile is one actual height graph. The cut K is not
part of its carrier. -/
def d8LipMiddleAbscissa (rL rU : ℝ) (gL c gU : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ rL then gL y else if rU ≤ y then gU y else c y

structure D8LipMiddleData (gL c gU : ℝ → ℝ) (lL rL rU lU : ℝ) : Prop where
  lower_order : lL ≤ rL
  middle_order : rL < rU
  upper_order : rU ≤ lU
  lower_seam : gL rL = c rL
  upper_seam : gU rU = c rU

namespace D8LipMiddleData

variable {gL c gU : ℝ → ℝ} {lL rL rU lU : ℝ}

/-- The three graph portions are exact restrictions of the one
middle graph, including the two endpoints at which they touch. -/
theorem restrictions (D : D8LipMiddleData gL c gU lL rL rU lU) :
    let G := d8LipMiddleAbscissa rL rU gL c gU
    EqOn G gL (Icc lL rL) ∧ EqOn G c (Icc rL rU) ∧ EqOn G gU (Icc rU lU) := by
  intro G
  refine ⟨?_,?_,?_⟩
  · intro y hy
    simp only [G,d8LipMiddleAbscissa,if_pos hy.2]
  · intro y hy
    by_cases hl : y ≤ rL
    · have hyL : y = rL := le_antisymm hl hy.1
      subst y
      simp only [G,d8LipMiddleAbscissa,if_pos le_rfl]
      exact D.lower_seam
    · by_cases hr : rU ≤ y
      · have hyU : y = rU := le_antisymm hy.2 hr
        subst y
        simp only [G,d8LipMiddleAbscissa,if_neg hl,if_pos le_rfl]
        exact D.upper_seam
      · simp only [G,d8LipMiddleAbscissa,if_neg hl,if_neg hr]
  · intro y hy
    have hl : ¬ y ≤ rL := not_le_of_gt (D.middle_order.trans_le hy.1)
    simp only [G,d8LipMiddleAbscissa,if_neg hl,if_pos hy.1]

/-- The exact image is the finite union of the original two splices
and the central translated graph. This is a carrier identity, not
a change of parameter or a claim about arclength. -/
theorem image_union (D : D8LipMiddleData gL c gU lL rL rU lU) :
    graphPoint (d8LipMiddleAbscissa rL rU gL c gU) '' Icc lL lU =
      ((graphPoint gL '' Icc lL rL) ∪ (graphPoint c '' Icc rL rU)) ∪
        (graphPoint gU '' Icc rU lU) := by
  let G := d8LipMiddleAbscissa rL rU gL c gU
  obtain ⟨HL,HC,HU⟩ := D.restrictions
  have eqGraph (f : ℝ → ℝ) (y : ℝ) (h : G y=f y) :
      graphPoint G y = graphPoint f y := by simp only [graphPoint,h]
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    by_cases hL : y ≤ rL
    · have hs : y ∈ Icc lL rL := ⟨hy.1,hL⟩
      exact Or.inl (Or.inl ⟨y,hs,(eqGraph gL y (HL hs)).symm⟩)
    · by_cases hU : rU ≤ y
      · have hs : y ∈ Icc rU lU := ⟨hU,hy.2⟩
        exact Or.inr ⟨y,hs,(eqGraph gU y (HU hs)).symm⟩
      · have hs : y ∈ Icc rL rU := ⟨(lt_of_not_ge hL).le,(lt_of_not_ge hU).le⟩
        exact Or.inl (Or.inr ⟨y,hs,(eqGraph c y (HC hs)).symm⟩)
  · rintro ((⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)|⟨y,hy,rfl⟩)
    · exact ⟨y,⟨hy.1,hy.2.trans (D.middle_order.le.trans D.upper_order)⟩,eqGraph gL y (HL hy)⟩
    · exact ⟨y,⟨D.lower_order.trans hy.1,hy.2.trans D.upper_order⟩,eqGraph c y (HC hy)⟩
    · exact ⟨y,⟨D.lower_order.trans (D.middle_order.le.trans hy.1),hy.2⟩,eqGraph gU y (HU hy)⟩

theorem compact_image (D : D8LipMiddleData gL c gU lL rL rU lU)
    (HL : ContinuousOn (graphPoint gL) (Icc lL rL))
    (HC : ContinuousOn (graphPoint c) (Icc rL rU))
    (HU : ContinuousOn (graphPoint gU) (Icc rU lU)) :
    IsCompact (graphPoint (d8LipMiddleAbscissa rL rU gL c gU) '' Icc lL lU) := by
  rw [D.image_union]
  exact ((isCompact_Icc.image_of_continuousOn HL).union
    (isCompact_Icc.image_of_continuousOn HC)).union (isCompact_Icc.image_of_continuousOn HU)

end D8LipMiddleData

/-- Two closed height patches share precisely the true seam, not a
whole part of their supports. Both parameter intervals are literal. -/
theorem d8GraphPoint_adjacent_images_inter
    {f g : ℝ → ℝ} {a m b : ℝ} (hL : a ≤ m) (hU : m ≤ b) (hEq : f m = g m) :
    (graphPoint f '' Icc a m) ∩ (graphPoint g '' Icc m b) = {graphPoint f m} := by
  have hF (t : ℝ) : (graphPoint f t).im = t := by simp [graphPoint,Complex.mul_im]
  have hG (t : ℝ) : (graphPoint g t).im = t := by simp [graphPoint,Complex.mul_im]
  ext z
  constructor
  · rintro ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    have hxy : x=y := by simpa only [hF,hG] using congrArg Complex.im (hxz.trans hyz.symm)
    have hm : m ≤ x := by rw [hxy]; exact hy.1
    have hxM : x=m := le_antisymm hx.2 hm
    exact Set.mem_singleton_iff.mpr (hxz.symm.trans (congrArg (graphPoint f) hxM))
  · intro hz
    have h := Set.mem_singleton_iff.mp hz
    subst z
    refine ⟨⟨m,⟨hL,le_rfl⟩,rfl⟩,⟨m,⟨le_rfl,hU⟩,?_⟩⟩
    simp only [graphPoint,hEq]

/-- The already certified depth separation orders the true right
guards of both fixed windows. No comparison between different cut
or chart choices is needed. -/
theorem d8ActualFixedWindow_middleData
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b ρ : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1) (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) (hDepth : q.V*q.S ≤ b)
    (χ : ℝ → ℝ) (right : Bool) :
    let w := d8AxisFixedWidth q
    let yL := (W (-(q.t₀ : ℂ))).im
    let yU := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im
    let lL := yL+w
    let aL := yL+2*w
    let rL := yL+4*w
    let lU := yU+w
    let aU := yU+2*w
    let rU := yU+4*w
    let xL := d8ActualOldHorizontalBank q W false right ρ
    let xU := fun u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let gL := joinedPhysical lL rL aL w ρ right χ xL
    let gU := fun y => joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-y)
    let c := fun y => χ y+sideSign right*ρ
    D8LipMiddleData gL c gU lL rL (-rU) (-lU) := by
  intro w yL yU lL aL rL lU aU rU xL xU gL gU c
  have hw := d8AxisFixedWidth_admissible q
  have HL0 := d8Chart_axisWidthGuard DL hw.1 hw.2
  have HU0 := d8Chart_axisWidthGuard (d8Chart_conjugate DU) hw.1 hw.2
  simp only [neg_neg,one_mul] at HL0 HU0
  have hWL : 0 < w := hw.1
  have hL : lL ≤ rL := by dsimp only [lL,rL]; linarith only [hWL]
  have hU : lU ≤ rU := by dsimp only [lU,rU]; linarith only [hWL]
  have hML : rL ∈ axisHeights q W := HL0.2.2.2.2.2 rL ⟨hL,le_rfl⟩
  have hMUr : rU ∈ axisHeights q (d8ConjugateChartFn Z) := HU0.2.2.2.2.2 rU ⟨hU,le_rfl⟩
  have hMU : -rU ∈ axisHeights q Z := by
    rw [d8ConjChart_axisHeights] at hMUr
    obtain ⟨u,hu,he⟩ := hMUr
    have hu' : u = -rU := by
      change -u = rU at he
      linarith only [he]
    simpa only [hu'] using hu
  have hc := actual_two_axis_seams_order DU DL hA hB hDepth hML hMU
  have hLa : lL < aL := HL0.2.1
  have hUa : lU < aU := HU0.2.1
  have hLr : aL+w ≤ rL := (show aL+w < rL from HL0.2.2.1).le
  have hUr : aU+w ≤ rU := (show aU+w < rU from HU0.2.2.1).le
  refine ⟨hL,hc.2.2,neg_le_neg hU,?_,?_⟩
  · exact joinedPhysical_eq_right right hWL hLa hLr
  · have H := joinedPhysical_eq_right (r := rU) (ρ := ρ) (χ := fun u => χ (-u))
      (x := xU) right hWL hUa hUr
    change joinedPhysical lU rU aU w ρ right (fun u => χ (-u)) xU (-(-rU)) =
      χ (-rU)+sideSign right*ρ
    simpa only [neg_neg] using H

end Nuttall.DeficitI
