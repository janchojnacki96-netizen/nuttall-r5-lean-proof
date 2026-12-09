import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.OrderClosed

namespace Nuttall

open MeasureTheory Set

/-- The open chamber of strictly increasing positive nodes. -/
def positiveOrderedNodes (n : ℕ) : Set (Fin n → ℝ) :=
  {x | StrictMono x ∧ ∀ i, 0 < x i}

theorem positiveOrderedNodes_nonempty (n : ℕ) : (positiveOrderedNodes n).Nonempty := by
  refine ⟨fun i => (i.val:ℝ)+1, ?_⟩
  refine ⟨?_, fun _ => by positivity⟩
  intro i j hij
  have H : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast hij
  change (i.val:ℝ)+1 < (j.val:ℝ)+1
  linarith

theorem positiveOrderedNodes_isOpen (n : ℕ) : IsOpen (positiveOrderedNodes n) := by
  let A (i j : Fin n) : Set (Fin n → ℝ) :=
    if i < j then {x | x i < x j} else Set.univ
  let B (i : Fin n) : Set (Fin n → ℝ) := {x | 0 < x i}
  have he : positiveOrderedNodes n = (⋂ i, ⋂ j, A i j) ∩ (⋂ i, B i) := by
    ext x
    simp only [positiveOrderedNodes,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter, B]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro hx i j
      by_cases h : i < j
      · simpa only [A,if_pos h,Set.mem_setOf_eq] using hx h
      · simp [A,h]
    · intro hx i j h
      simpa only [A,if_pos h,Set.mem_setOf_eq] using hx i j
  rw [he]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    by_cases h : i < j
    · simpa only [A, if_pos h] using isOpen_lt (continuous_apply i) (continuous_apply j)
    · simp [A,h,isOpen_univ]
  · apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (continuous_apply i)

theorem positiveOrderedNodes_volume_pos (n : ℕ) :
    0 < volume (positiveOrderedNodes n) :=
  IsOpen.measure_pos volume (positiveOrderedNodes_isOpen n) (positiveOrderedNodes_nonempty n)

/-- An ordered double integral is strictly positive whenever its integrand
is integrable and pointwise positive in the ordered chamber. -/
theorem integral_pos_on_positiveOrderedNodes_prod {n : ℕ}
    (f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hi : IntegrableOn f (positiveOrderedNodes n ×ˢ positiveOrderedNodes n) volume)
    (hf : ∀ p ∈ positiveOrderedNodes n ×ˢ positiveOrderedNodes n, 0 < f p) :
    0 < ∫ p in positiveOrderedNodes n ×ˢ positiveOrderedNodes n, f p := by
  let s := positiveOrderedNodes n ×ˢ positiveOrderedNodes n
  have hs : IsOpen s := (positiveOrderedNodes_isOpen n).prod (positiveOrderedNodes_isOpen n)
  have hn : s.Nonempty := (positiveOrderedNodes_nonempty n).prod (positiveOrderedNodes_nonempty n)
  have hpos : 0 < volume s := IsOpen.measure_pos volume hs hn
  change 0 < ∫ p in s, f p
  have H : 0 ≤ᵐ[volume.restrict s] f :=
    (ae_restrict_iff' hs.measurableSet).mpr (Filter.Eventually.of_forall fun x hx => (hf x hx).le)
  refine (integral_pos_iff_support_of_nonneg_ae H hi).2 ?_
  have hsub : s ⊆ Function.support f := fun x hx => (hf x hx).ne'
  apply hpos.trans_le
  have hself : volume.restrict s s = volume s := by
    rw [Measure.restrict_apply hs.measurableSet, Set.inter_self]
  rw [← hself]
  exact measure_mono hsub

#print axioms positiveOrderedNodes_volume_pos
#print axioms integral_pos_on_positiveOrderedNodes_prod

end Nuttall
