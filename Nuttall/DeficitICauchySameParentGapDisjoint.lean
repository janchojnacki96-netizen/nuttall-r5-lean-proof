import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Basic

namespace Nuttall.DeficitI
open Set

/-- Distinct adjacent gaps from one finite event set cannot share
an interior parameter. This keeps two subdivisions of the SAME
physical source distinct independently of parent-contact controls. -/
theorem physical_adjacent_parameter_gaps_disjoint
    {E : Set ℝ} {a b c d : ℝ}
    (ha : a∈E) (hb : b∈E) (hc : c∈E) (hd : d∈E)
    (h₁ : Disjoint (Ioo a b) E) (h₂ : Disjoint (Ioo c d) E)
    (hne : (a,b)≠(c,d)) : Disjoint (Ioo a b) (Ioo c d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hL : a=c := by
    rcases lt_trichotomy a c with h|h|h
    · exact ((Set.disjoint_left.mp h₁ ⟨h,hy.1.trans hx.2⟩) hc).elim
    · exact h
    · exact ((Set.disjoint_left.mp h₂ ⟨h,hx.1.trans hy.2⟩) ha).elim
  have hR : b=d := by
    rcases lt_trichotomy b d with h|h|h
    · exact ((Set.disjoint_left.mp h₂ ⟨hy.1.trans hx.2,h⟩) hb).elim
    · exact h
    · exact ((Set.disjoint_left.mp h₁ ⟨hx.1.trans hy.2,h⟩) hd).elim
  exact hne (Prod.ext hL hR)

/-- Transport the disjoint strict parameter intervals by the
existing genuine injective physical parent curve. -/
theorem physical_same_parent_gap_images_disjoint
    {α : Type*} {γ : ℝ→α} {J : Set ℝ} {a b c d : ℝ}
    (hInj : InjOn γ J) (hJ₁ : Ioo a b ⊆ J) (hJ₂ : Ioo c d ⊆ J)
    (hG : Disjoint (Ioo a b) (Ioo c d)) :
    Disjoint (γ '' Ioo a b) (γ '' Ioo c d) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have H : y=x := hInj (hJ₂ hy) (hJ₁ hx) he
  exact (Set.disjoint_left.mp hG hx) (H ▸ hy)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_adjacent_parameter_gaps_disjoint
#print axioms Nuttall.DeficitI.physical_same_parent_gap_images_disjoint
