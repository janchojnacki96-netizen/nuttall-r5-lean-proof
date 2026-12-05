import Mathlib.Order.SuccPred.LinearLocallyFinite

namespace Nuttall

open Set

/-- An infinite linear order with finite lower sections has the order
type of the natural numbers. With a deterministic tie breaker this
provides both a surjective enumeration and a monotone radius order. -/
noncomputable def orderIsoNatOfFiniteLowerSections
    (X : Type*) [LinearOrder X] [Infinite X]
    (h : ∀ x : X, (Iic x).Finite) : ℕ ≃o X := by
  classical
  let a : X := Infinite.natEmbedding X 0
  let S := (h a).toFinset
  have ha : a∈S := (h a).mem_toFinset.mpr le_rfl
  have hS : S.Nonempty := ⟨a,ha⟩
  let m := S.min' hS
  have hma : m≤a := S.min'_le a ha
  have hmb (y : X) : m≤y := by
    by_cases hy : y≤a
    · exact S.min'_le y ((h a).mem_toFinset.mpr hy)
    · exact hma.trans (lt_of_not_ge hy).le
  letI : OrderBot X :=
    { bot := m
      bot_le := hmb }
  letI : NoMaxOrder X := ⟨fun x => by
    by_contra! H
    have E : Iic x = (univ : Set X) := Set.eq_univ_of_forall H
    exact Set.infinite_univ (E ▸ h x)⟩
  letI : LocallyFiniteOrder X :=
    LocallyFiniteOrder.ofFiniteIcc (fun a b => (h b).subset (fun _ hx => hx.2))
  letI := LinearLocallyFiniteOrder.succOrder X
  letI := LinearLocallyFiniteOrder.predOrder X
  exact (orderIsoNatOfLinearSuccPredArch (ι:=X)).symm

#print axioms orderIsoNatOfFiniteLowerSections

end Nuttall
