import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Nuttall

open scoped BigOperators

/-- Count a family of tags that injects into a finite set of points
with prescribed natural multiplicities. Repeated tags at the same
point are counted by the allowed index, not as different points. -/
theorem card_le_sum_of_multiplicity_tags {α β : Type*} [Fintype α] [Fintype β]
    (point : α → β) (tag : α → ℕ) (mult : β → ℕ)
    (hbound : ∀ a, tag a < mult (point a))
    (hinj : Function.Injective (fun a => (point a,tag a))) :
    Fintype.card α ≤ ∑ z : β,mult z := by
  let f (a : α) : Σ z : β, Fin (mult z) := ⟨point a,⟨tag a,hbound a⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    apply hinj
    exact congrArg (fun p : Σ z : β, Fin (mult z) => (p.1,p.2.val)) h
  have H := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_sigma,Fintype.card_fin] using H

#print axioms card_le_sum_of_multiplicity_tags

end Nuttall
