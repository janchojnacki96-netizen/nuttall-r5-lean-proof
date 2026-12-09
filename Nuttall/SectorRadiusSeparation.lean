import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace Nuttall

/-- Among n+1 radii spaced by two, some radius avoids distance less
than one from n prescribed radii. Repeated prescribed radii are
allowed; we count their tags, not distinct values. -/
theorem exists_radius_avoiding_finite_tags {α : Type*} [Fintype α]
    (T : ℝ) (r : α → ℝ) :
    ∃ j : Fin (Fintype.card α+1), ∀ p : α, 1≤|T+2*(j.val:ℝ)-r p| := by
  classical
  by_contra! h
  choose p hp using h
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    have H := hp i
    have J := hp j
    rw [← hij] at J
    have hi := abs_lt.mp H
    have hj := abs_lt.mp J
    have D : (i.val:ℝ)-(j.val:ℝ)<1 ∧ (j.val:ℝ)-(i.val:ℝ)<1 := by
      constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
    have h₁ : i.val < j.val+1 := by exact_mod_cast (show (i.val:ℝ)<(j.val:ℝ)+1 by linarith [D.1])
    have h₂ : j.val < i.val+1 := by exact_mod_cast (show (j.val:ℝ)<(i.val:ℝ)+1 by linarith [D.2])
    omega
  have H := Fintype.card_le_of_injective p hp_inj
  simp only [Fintype.card_fin] at H
  omega

#print axioms exists_radius_avoiding_finite_tags

end Nuttall
