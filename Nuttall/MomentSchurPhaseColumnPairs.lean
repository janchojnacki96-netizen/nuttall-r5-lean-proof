import Nuttall.MomentSchurPhaseBoxContent

namespace Nuttall

open scoped BigOperators Classical

/-- Adjacent, disjoint ordered pairs carry opposite angles; the other
columns carry phase zero. The full phase is therefore exactly the
sum of pair-imbalance terms. -/
theorem schurPhase_adjacent_columns_angle {m : ℕ} (T : Finset ℕ)
    (hT : ∀ i∈T, i+1<m)
    (hdis : ∀ i∈T, ∀ j∈T, i≠j → i≠j+1 ∧ i+1≠j)
    (C θ : Fin m → ℝ)
    (hopp : ∀ i (hi : i∈T), θ ⟨i+1,hT i hi⟩= -θ ⟨i,by have := hT i hi; omega⟩)
    (hzero : ∀ a : Fin m, (∀ i∈T, a.val≠i ∧ a.val≠i+1) → θ a=0) :
    (∑ a, C a*θ a) =
      ∑ i : T, θ ⟨i.val,by have := hT i.val i.property; omega⟩ *
        (C ⟨i.val,by have := hT i.val i.property; omega⟩-C ⟨i.val+1,hT i.val i.property⟩) := by
  let f (i : T) : Fin m := ⟨i.val,by have := hT i.val i.property; omega⟩
  let g (i : T) : Fin m := ⟨i.val+1,hT i.val i.property⟩
  let e : Sum T T → Fin m := Sum.elim f g
  have he : Function.Injective e := by
    intro x y heq
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (Subtype.ext (congrArg Fin.val heq))
      | inr j =>
        have HH : i.val=j.val+1 := congrArg Fin.val heq
        have hne : i.val≠j.val := by omega
        exact False.elim ((hdis i.val i.property j.val j.property hne).1 HH)
    | inr i =>
      cases y with
      | inl j =>
        have HH : i.val+1=j.val := congrArg Fin.val heq
        have hne : i.val≠j.val := by omega
        exact False.elim ((hdis i.val i.property j.val j.property hne).2 HH)
      | inr j =>
        have HH : i.val+1=j.val+1 := congrArg Fin.val heq
        exact congrArg Sum.inr (Subtype.ext (by omega))
  have hz (a : Fin m) (ha : a∉Set.range e) : C a*θ a=0 := by
    suffices H : θ a=0 by rw [H,mul_zero]
    apply hzero
    intro i hi
    constructor
    · intro H
      exact ha ⟨Sum.inl ⟨i,hi⟩, Fin.ext H.symm⟩
    · intro H
      exact ha ⟨Sum.inr ⟨i,hi⟩, Fin.ext H.symm⟩
  rw [← Fintype.sum_of_injective e he (fun p => C (e p)*θ (e p)) (fun a => C a*θ a) hz (fun _ => rfl),
    Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change C (f i)*θ (f i)+C (g i)*θ (g i)=θ (f i)*(C (f i)-C (g i))
  rw [show θ (g i) = -θ (f i) from hopp i.val i.property]
  ring

#print axioms schurPhase_adjacent_columns_angle

end Nuttall
