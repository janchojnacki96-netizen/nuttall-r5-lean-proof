import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Integral on a genuine restricted product measure. -/
def c8Rect
    (μ : Measure α)
    (G : α × α → ℂ)
    (S T : Set α) : ℂ :=
  ∫ z, G z ∂((μ.restrict S).prod (μ.restrict T))

/-- Complement of the four near rectangles. -/
def c8FarPairs (U V : Set α) : Set (α × α) :=
  ((U ∪ V) ×ˢ (U ∪ V))ᶜ

section Partition

variable (μ : Measure α) [SigmaFinite μ]

/-- The C4 product space and the ordinary Cartesian
product carry the same integral under enumeration. -/
theorem c8_integral_finTwo
    (G : α × α → ℂ) :
    (∫ x : Fin 2 → α, G (x 0, x 1)
      ∂(Measure.pi (fun _ : Fin 2 => μ))) =
    ∫ z, G z ∂(μ.prod μ) := by
  exact
    (measurePreserving_finTwoArrow μ).integral_comp' G

theorem c8_rect_eq_setIntegral
    (G : α × α → ℂ)
    (S T : Set α) :
    c8Rect μ G S T =
      ∫ z in S ×ˢ T, G z ∂(μ.prod μ) := by
  unfold c8Rect
  rw [Measure.prod_restrict]

/-- Split the first coordinate of a rectangle. -/
theorem c8_rect_union_left
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (U V T : Set α)
    (hUV : Disjoint U V)
    (hV : MeasurableSet V)
    (hT : MeasurableSet T) :
    c8Rect μ G (U ∪ V) T =
      c8Rect μ G U T + c8Rect μ G V T := by
  simp only [c8_rect_eq_setIntegral, Set.union_prod]
  exact setIntegral_union
    (Set.disjoint_prod.mpr (Or.inl hUV))
    (hV.prod hT)
    hG.integrableOn hG.integrableOn

/-- Split the second coordinate of a rectangle. -/
theorem c8_rect_union_right
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (S U V : Set α)
    (hUV : Disjoint U V)
    (hS : MeasurableSet S)
    (hV : MeasurableSet V) :
    c8Rect μ G S (U ∪ V) =
      c8Rect μ G S U + c8Rect μ G S V := by
  simp only [c8_rect_eq_setIntegral, Set.prod_union]
  exact setIntegral_union
    (Set.disjoint_prod.mpr (Or.inr hUV))
    (hS.prod hV)
    hG.integrableOn hG.integrableOn

/-- Exact decomposition of the near product region. -/
theorem c8_four_rectangles
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    c8Rect μ G (U ∪ V) (U ∪ V) =
      (c8Rect μ G U U + c8Rect μ G U V) +
      (c8Rect μ G V U + c8Rect μ G V V) := by
  rw [c8_rect_union_left μ G hG U V (U ∪ V)
    hUV hV (hU.union hV)]
  rw [c8_rect_union_right μ G hG U U V hUV hU hV,
    c8_rect_union_right μ G hG V U V hUV hV hV]

/-- Full integral: four near rectangles and one
remainder containing every pair with a far point. -/
theorem c8_pair_partition
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    (∫ z, G z ∂(μ.prod μ)) =
      ((c8Rect μ G U U + c8Rect μ G U V) +
        (c8Rect μ G V U + c8Rect μ G V V)) +
      (∫ z in c8FarPairs U V, G z ∂(μ.prod μ)) := by
  have hN : MeasurableSet (U ∪ V) := hU.union hV
  calc
    _ = c8Rect μ G (U ∪ V) (U ∪ V) +
          (∫ z in c8FarPairs U V,
            G z ∂(μ.prod μ)) := by
      rw [c8_rect_eq_setIntegral, c8FarPairs]
      exact
        (integral_add_compl (hN.prod hN) hG).symm
    _ = _ := by
      rw [c8_four_rectangles μ G hG U V hU hV hUV]

/-- First-order decomposition. -/
theorem c8_single_partition
    (G : α → ℂ)
    (hG : Integrable G μ)
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    (∫ x, G x ∂μ) =
      ((∫ x in U, G x ∂μ) +
        (∫ x in V, G x ∂μ)) +
      (∫ x in (U ∪ V)ᶜ, G x ∂μ) := by
  calc
    _ = (∫ x in U ∪ V, G x ∂μ) +
          (∫ x in (U ∪ V)ᶜ, G x ∂μ) :=
      (integral_add_compl (hU.union hV) hG).symm
    _ = _ := by
      rw [setIntegral_union hUV hV
        hG.integrableOn hG.integrableOn]

end Partition
