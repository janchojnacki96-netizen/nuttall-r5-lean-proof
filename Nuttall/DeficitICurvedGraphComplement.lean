import Nuttall.DeficitICurvedRoot
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.ProjIcc

/-! A purely topological straightening of a compact horizontal graph.
Path connectedness is proved using intersecting convex half-planes. -/
namespace Nuttall.DeficitI.CurvedGraphComplement

open Set Complex
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot

noncomputable section

/-- Write a vertical segment directly in Cartesian coordinates. -/
def verticalSegment (a lo hi : ℝ) : Set ℂ :=
  {z | z.im∈Icc lo hi ∧ z.re=a}

/-- The compact graph is parameterized by its imaginary coordinate. -/
def horizontalGraph (lo hi : ℝ) (χ : ℝ→ℝ) : Set ℂ :=
  (fun t => cartPoint (χ t) t) '' Icc lo hi

theorem mem_horizontalGraph {lo hi : ℝ} {χ : ℝ→ℝ} {z : ℂ} :
    z∈horizontalGraph lo hi χ ↔ z.im∈Icc lo hi ∧ z.re=χ z.im := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa only [cartPoint_re,cartPoint_im] using And.intro ht (rfl : χ t=χ t)
  · rintro ⟨hy,hx⟩
    exact ⟨z.im,hy,Complex.ext (by simpa only [cartPoint_re] using hx.symm)
      (by simp only [cartPoint_im])⟩

theorem isCompact_horizontalGraph {lo hi : ℝ} {χ : ℝ→ℝ}
    (hχ : ContinuousOn χ (Icc lo hi)) : IsCompact (horizontalGraph lo hi χ) := by
  apply isCompact_Icc.image_of_continuousOn
  unfold cartPoint
  exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

/-- Extend by clamping the imaginary height to the interval. -/
def clampedGraphFunction {lo hi : ℝ} (h : lo≤hi) (χ : ℝ→ℝ) : ℝ→ℝ :=
  IccExtend h (fun t : Icc lo hi => χ t)

theorem clampedGraphFunction_eq {lo hi : ℝ} {h : lo≤hi} {χ : ℝ→ℝ} {t : ℝ}
    (ht : t∈Icc lo hi) : clampedGraphFunction h χ t=χ t :=
  IccExtend_of_mem h (fun t : Icc lo hi => χ t) ht

theorem continuous_clampedGraphFunction {lo hi : ℝ} (h : lo≤hi) {χ : ℝ→ℝ}
    (hχ : ContinuousOn χ (Icc lo hi)) : Continuous (clampedGraphFunction h χ) := by
  unfold clampedGraphFunction
  rw [continuous_IccExtend_iff]
  exact continuousOn_iff_continuous_restrict.mp hχ

/-- A horizontal shear, preserving imaginary height. When the input is
the curved cut, its real coordinate becomes a. -/
def straightenGraph (a : ℝ) {lo hi : ℝ} (h : lo≤hi) (χ : ℝ→ℝ)
    (hχ : ContinuousOn χ (Icc lo hi)) : ℂ ≃ₜ ℂ where
  toFun z := cartPoint (z.re+a-clampedGraphFunction h χ z.im) z.im
  invFun z := cartPoint (z.re-a+clampedGraphFunction h χ z.im) z.im
  left_inv z := by
    apply Complex.ext
    · simp only [cartPoint_re,cartPoint_im]
      ring
    · simp only [cartPoint_im]
  right_inv z := by
    apply Complex.ext
    · simp only [cartPoint_re,cartPoint_im]
      ring
    · simp only [cartPoint_im]
  continuous_toFun := by
    have H := (continuous_clampedGraphFunction h hχ).comp Complex.continuous_im
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.add continuous_const).sub H)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im))
  continuous_invFun := by
    have H := (continuous_clampedGraphFunction h hχ).comp Complex.continuous_im
    unfold cartPoint
    exact (Complex.continuous_ofReal.comp ((Complex.continuous_re.sub continuous_const).add H)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp Complex.continuous_im))

@[simp] theorem straightenGraph_im (a : ℝ) {lo hi : ℝ} (h : lo≤hi) (χ : ℝ→ℝ)
    (hχ : ContinuousOn χ (Icc lo hi)) (z : ℂ) : (straightenGraph a h χ hχ z).im=z.im := by
  exact cartPoint_im _ _

@[simp] theorem straightenGraph_re (a : ℝ) {lo hi : ℝ} (h : lo≤hi) (χ : ℝ→ℝ)
    (hχ : ContinuousOn χ (Icc lo hi)) (z : ℂ) :
    (straightenGraph a h χ hχ z).re=z.re+a-clampedGraphFunction h χ z.im := by
  exact cartPoint_re _ _

theorem straightenGraph_preimage_verticalSegment (a : ℝ) {lo hi : ℝ} (h : lo≤hi)
    (χ : ℝ→ℝ) (hχ : ContinuousOn χ (Icc lo hi)) :
    straightenGraph a h χ hχ ⁻¹' verticalSegment a lo hi=horizontalGraph lo hi χ := by
  ext z
  rw [mem_horizontalGraph,mem_preimage]
  change ((straightenGraph a h χ hχ z).im∈Icc lo hi ∧ (straightenGraph a h χ hχ z).re=a) ↔ _
  rw [straightenGraph_im,straightenGraph_re]
  constructor
  · intro H
    exact ⟨H.1,by
      have K := H.2
      rw [clampedGraphFunction_eq H.1] at K
      linarith⟩
  · intro H
    exact ⟨H.1,by rw [clampedGraphFunction_eq H.1,H.2]; ring⟩

theorem straightenGraph_image_horizontalGraph (a : ℝ) {lo hi : ℝ} (h : lo≤hi)
    (χ : ℝ→ℝ) (hχ : ContinuousOn χ (Icc lo hi)) :
    straightenGraph a h χ hχ '' horizontalGraph lo hi χ=verticalSegment a lo hi := by
  rw [← straightenGraph_preimage_verticalSegment a h χ hχ]
  exact image_preimage_eq _ (straightenGraph a h χ hχ).surjective

/-- If the ends already have real coordinate a, the straightening
fixes the two complementary vertical strips beyond both endpoints. -/
theorem straightenGraph_eq_self_of_outside_heights (a : ℝ) {lo hi : ℝ} (h : lo≤hi)
    (χ : ℝ→ℝ) (hχ : ContinuousOn χ (Icc lo hi)) (hlo : χ lo=a) (hhi : χ hi=a)
    {z : ℂ} (hz : z.im≤lo ∨ hi≤z.im) :
    straightenGraph a h χ hχ z=z := by
  have E : clampedGraphFunction h χ z.im=a := by
    unfold clampedGraphFunction
    rcases hz with hz|hz
    · exact (IccExtend_of_le_left h (fun t : Icc lo hi => χ t) hz).trans hlo
    · exact (IccExtend_of_right_le h (fun t : Icc lo hi => χ t) hz).trans hhi
  apply Complex.ext
  · rw [straightenGraph_re,E,add_sub_cancel_right]
  · exact straightenGraph_im a h χ hχ z

/-- The complement of a bounded vertical segment is the union of
four intersecting convex half-planes, including when lo=hi. -/
theorem isPathConnected_verticalSegment_compl (a lo hi : ℝ) :
    IsPathConnected (verticalSegment a lo hi)ᶜ := by
  let L : Set ℂ := {z | z.re<a}
  let R : Set ℂ := {z | a<z.re}
  let U : Set ℂ := {z | hi<z.im}
  let D : Set ℂ := {z | z.im<lo}
  have hL : IsPathConnected L := (convex_halfSpace_re_lt a).isPathConnected
    ⟨cartPoint (a-1) (hi+1),by simp [L]⟩
  have hR : IsPathConnected R := (convex_halfSpace_re_gt a).isPathConnected
    ⟨cartPoint (a+1) (hi+1),by simp [R]⟩
  have hU : IsPathConnected U := (convex_halfSpace_im_gt hi).isPathConnected
    ⟨cartPoint (a+1) (hi+1),by simp [U]⟩
  have hD : IsPathConnected D := (convex_halfSpace_im_lt lo).isPathConnected
    ⟨cartPoint (a+1) (lo-1),by simp [D]⟩
  have hUL : (U∩L).Nonempty := ⟨cartPoint (a-1) (hi+1),by simp [U,L]⟩
  have hULR : ((U∪L)∩R).Nonempty :=
    ⟨cartPoint (a+1) (hi+1),Or.inl (by simp [U]),by simp [R]⟩
  have hULRD : (((U∪L)∪R)∩D).Nonempty :=
    ⟨cartPoint (a+1) (lo-1),Or.inr (by simp [R]),by simp [D]⟩
  have HE : (verticalSegment a lo hi)ᶜ=((U∪L)∪R)∪D := by
    ext z
    change ¬ (z.im∈Icc lo hi ∧ z.re=a) ↔ ((hi<z.im ∨ z.re<a) ∨ a<z.re) ∨ z.im<lo
    rw [mem_Icc]
    constructor
    · intro H
      rcases lt_trichotomy z.re a with ha|ha|ha
      · exact Or.inl (Or.inl (Or.inr ha))
      · rcases le_or_gt lo z.im with hy|hy
        · exact Or.inl (Or.inl (Or.inl (lt_of_not_ge (fun hh => H ⟨⟨hy,hh⟩,ha⟩))))
        · exact Or.inr hy
      · exact Or.inl (Or.inr ha)
    · rintro H ⟨⟨h₁,h₂⟩,h₃⟩
      rcases H with ((hy|hx)|hx)|hy <;> linarith
  rw [HE]
  exact ((hU.union hL hUL).union hR hULR).union hD hULRD

theorem isPathConnected_horizontalGraph_compl {lo hi : ℝ} {χ : ℝ→ℝ}
    (h : lo≤hi) (hχ : ContinuousOn χ (Icc lo hi)) :
    IsPathConnected (horizontalGraph lo hi χ)ᶜ := by
  rw [← straightenGraph_preimage_verticalSegment 0 h χ hχ,← preimage_compl]
  exact (straightenGraph 0 h χ hχ).isPathConnected_preimage.mpr
    (isPathConnected_verticalSegment_compl 0 lo hi)

theorem isPreconnected_horizontalGraph_compl {lo hi : ℝ} {χ : ℝ→ℝ}
    (h : lo≤hi) (hχ : ContinuousOn χ (Icc lo hi)) :
    IsPreconnected (horizontalGraph lo hi χ)ᶜ :=
  (isPathConnected_horizontalGraph_compl h hχ).isConnected.isPreconnected

theorem curvedCut_eq_horizontalGraph (b : ℝ) (χ : ℝ→ℝ) :
    curvedCut b χ=horizontalGraph (-b) b χ := by
  ext z
  exact mem_horizontalGraph.symm

/-- Adapter to the existing cut of B. No derivative, analyticity or
Cauchy-transform hypothesis is used. -/
theorem isPathConnected_curvedCut_compl {b : ℝ} {χ : ℝ→ℝ} (hb : 0≤b)
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    IsPathConnected (curvedCut b χ)ᶜ := by
  rw [curvedCut_eq_horizontalGraph]
  exact isPathConnected_horizontalGraph_compl (neg_le_self hb) hχ

theorem isPreconnected_curvedCut_compl {b : ℝ} {χ : ℝ→ℝ} (hb : 0≤b)
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    IsPreconnected (curvedCut b χ)ᶜ :=
  (isPathConnected_curvedCut_compl hb hχ).isConnected.isPreconnected

end
end Nuttall.DeficitI.CurvedGraphComplement

#print axioms Nuttall.DeficitI.CurvedGraphComplement.straightenGraph_image_horizontalGraph
#print axioms Nuttall.DeficitI.CurvedGraphComplement.isPathConnected_verticalSegment_compl
#print axioms Nuttall.DeficitI.CurvedGraphComplement.isPathConnected_curvedCut_compl
#print axioms Nuttall.DeficitI.CurvedGraphComplement.isPreconnected_curvedCut_compl
