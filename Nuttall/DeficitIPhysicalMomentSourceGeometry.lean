import Nuttall.DeficitIPhysicalMomentContour
import Nuttall.DeficitICurvedGraphComplement
import Nuttall.DeficitISzegoRegularizedTrace
import Mathlib.Topology.ContinuousOn
import Mathlib.Tactic

/-! The actual upward D1 source has the moved cut and the two
unchanged vertical rays as its closed range. The same endpoint
identities used by D1 provide continuity, not an extra source
hypothesis. No boundary trace or operator is defined here. -/
namespace Nuttall.DeficitI

open Complex Set Filter Metric
open scoped Topology
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedGraphComplement
open Nuttall.DeficitI.SzegoRegularizedTrace

noncomputable section

set_option autoImplicit false

/-- The two closed vertical rays, including the common endpoints
which are null for the moment integrals. -/
def physicalUpwardRayCarrier (a b : ℝ) : Set ℂ :=
  {z | z.re=a ∧ (z.im≤ -b ∨ b≤z.im)}

private theorem height_at_tip_of_not_interior {b y : ℝ}
    (hy : y∈Icc (-b) b) (hn : y∉Ioo (-b) b) :
    y= -b ∨ y=b := by
  by_cases h : y= -b
  · exact Or.inl h
  · have hleft : -b<y := lt_of_le_of_ne hy.1 (Ne.symm h)
    exact Or.inr (le_antisymm hy.2 (le_of_not_gt (fun hh => hn ⟨hleft,hh⟩)))

/-- The exact parameter used by physicalMomentDensity has one closed
range, not a new contour built from unrelated pieces. -/
theorem physicalMomentPoint_range_eq {a b : ℝ} {χ : ℝ → ℝ}
    (hends : χ (-b)=a ∧ χ b=a) :
    range (physicalMomentPoint a b χ)=curvedCut b χ ∪ physicalUpwardRayCarrier a b := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    by_cases hy : y∈Ioo (-b) b
    · left
      rw [physicalMomentPoint,if_pos hy]
      exact ⟨by simpa only [cartPoint_im] using Ioo_subset_Icc_self hy,
        by simp only [cartPoint_re,cartPoint_im]⟩
    · right
      rw [physicalMomentPoint,if_neg hy]
      refine ⟨cartPoint_re _ _,?_⟩
      rw [cartPoint_im]
      rcases le_or_gt y (-b) with h|h
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt (fun hr => hy ⟨h,hr⟩))
  · intro hz
    refine ⟨z.im,?_⟩
    rcases hz with hc|hr
    · by_cases hy : z.im∈Ioo (-b) b
      · rw [physicalMomentPoint,if_pos hy]
        apply Complex.ext
        · simpa only [cartPoint_re] using hc.2.symm
        · exact cartPoint_im _ _
      · have ha : z.re=a := by
          rw [hc.2]
          rcases height_at_tip_of_not_interior hc.1 hy with e|e
          · rw [e,hends.1]
          · rw [e,hends.2]
        rw [physicalMomentPoint,if_neg hy]
        exact Complex.ext (by simpa only [cartPoint_re] using ha.symm) (cartPoint_im _ _)
    · have hy : z.im∉Ioo (-b) b := by
        intro hh
        rcases hr.2 with h|h
        · exact (not_lt_of_ge h) hh.1
        · exact (not_lt_of_ge h) hh.2
      rw [physicalMomentPoint,if_neg hy]
      exact Complex.ext (by simpa only [cartPoint_re] using hr.1.symm) (cartPoint_im _ _)

theorem physicalMomentPoint_continuous {a b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b)=a ∧ χ b=a) :
    Continuous (physicalMomentPoint a b χ) := by
  let f := fun y : ℝ => cartPoint (χ y) y
  let V := Icc (-b) b
  let T := (Ioo (-b) b)ᶜ
  have hf : ContinuousOn f V := by
    unfold f V cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hγV : ContinuousOn (physicalMomentPoint a b χ) V := by
    apply hf.congr
    intro y hy
    by_cases h : y∈Ioo (-b) b
    · simp only [physicalMomentPoint,h,if_true,f]
    · have htip : χ y=a := by
        rcases height_at_tip_of_not_interior hy h with e|e
        · rw [e,hends.1]
        · rw [e,hends.2]
      simp only [physicalMomentPoint,h,if_false,f,htip]
  have hg : Continuous (cartPoint a) := by unfold cartPoint; fun_prop
  have hγT : ContinuousOn (physicalMomentPoint a b χ) T :=
    hg.continuousOn.congr (fun y (hy : y∉Ioo (-b) b) => by
      simp only [physicalMomentPoint,hy,if_false])
  have H := hγV.union_of_isClosed hγT isClosed_Icc isOpen_Ioo.isClosed_compl
  apply continuousOn_univ.mp (H.mono ?_)
  intro y _
  by_cases h : y∈Ioo (-b) b
  · exact Or.inl (Ioo_subset_Icc_self h)
  · exact Or.inr h

theorem physicalMomentPoint_isClosed_range {a b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b)=a ∧ χ b=a) :
    IsClosed (range (physicalMomentPoint a b χ)) := by
  rw [physicalMomentPoint_range_eq hends]
  apply IsClosed.union
  · rw [curvedCut_eq_horizontalGraph]
    exact (isCompact_horizontalGraph hχ).isClosed
  · change IsClosed ({z : ℂ | z.re=a} ∩
      ({z : ℂ | z.im≤ -b} ∪ {z : ℂ | b≤z.im}))
    exact (isClosed_eq Complex.continuous_re continuous_const).inter
      ((isClosed_le Complex.continuous_im continuous_const).union
        (isClosed_le continuous_const Complex.continuous_im))

/-- The source separation needed for a Cauchy integral at any fixed
off-contour point is a consequence of actual cut geometry. It is
not a uniform transverse gap near a bank. -/
theorem physicalMomentPoint_gap_off_range {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b)=a ∧ χ b=a)
    (hw : w∉range (physicalMomentPoint a b χ)) :
    ∃ η>0, ∀ y : ℝ, η≤‖physicalMomentPoint a b χ y-w‖ := by
  have H := (physicalMomentPoint_isClosed_range hχ hends).isOpen_compl
  have hw' : w∈(range (physicalMomentPoint a b χ))ᶜ := hw
  obtain ⟨η,hη,hBall⟩ := Metric.mem_nhds_iff.mp (H.mem_nhds hw')
  refine ⟨η,hη,fun y => le_of_not_gt ?_⟩
  intro hy
  have hy' : physicalMomentPoint a b χ y∈ball w η := by
    simpa only [mem_ball,dist_eq_norm] using hy
  exact (hBall hy') ⟨y,rfl⟩

/-- In particular exactly the same HS graph data used by hMom gives
these source properties, without choosing a replacement graph. -/
theorem physicalMomentPoint_geometry_of_szegoData {a b M L C : ℝ}
    {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}
    (D : SzegoData a b M L C χ χ' g U) :
    Continuous (physicalMomentPoint a b χ) ∧
    range (physicalMomentPoint a b χ)=curvedCut b χ ∪ physicalUpwardRayCarrier a b ∧
    IsClosed (range (physicalMomentPoint a b χ)) := by
  have he := And.intro D.left_end D.right_end
  exact ⟨physicalMomentPoint_continuous D.graph_cont he,
    physicalMomentPoint_range_eq he,physicalMomentPoint_isClosed_range D.graph_cont he⟩

end

#print axioms Nuttall.DeficitI.physicalMomentPoint_range_eq
#print axioms Nuttall.DeficitI.physicalMomentPoint_gap_off_range
#print axioms Nuttall.DeficitI.physicalMomentPoint_geometry_of_szegoData

end Nuttall.DeficitI
