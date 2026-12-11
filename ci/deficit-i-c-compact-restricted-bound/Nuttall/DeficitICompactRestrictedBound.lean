import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Basic

/-! A genuine uniform bound on the punctured compact support,
from local punctured bounds also at the omitted points. Finite
deletion alone is not used. -/
namespace Nuttall.DeficitI

open Set Filter
open scoped Topology

set_option autoImplicit false

/-- Use one open directed cover so the resulting bound is
uniform even as a point of the regular subset approaches the
excluded set. No continuity of the values on the excluded
set, or extension agreeing there, is needed. -/
theorem compact_restricted_norm_bound_of_local
    {X V : Type*} [TopologicalSpace X] [SeminormedAddGroup V]
    {K S : Set X} {F : X→V}
    (hK : IsCompact K)
    (hLocal : ∀ x∈K, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, y∈S → ‖F y‖≤C) :
    ∃ C : ℝ, ∀ x∈K∩S, ‖F x‖≤C := by
  let U (C : ℝ) := interior {y : X | y∈S → ‖F y‖≤C}
  have hOpen (C : ℝ) : IsOpen (U C) := isOpen_interior
  have hMono {C D : ℝ} (h : C≤D) : U C⊆U D :=
    interior_mono (fun _ hy hys => (hy hys).trans h)
  have hCover : K⊆⋃ C, U C := by
    intro x hx
    obtain ⟨C,hC⟩ := hLocal x hx
    exact Set.mem_iUnion.2 ⟨C,mem_interior_iff_mem_nhds.mpr hC⟩
  obtain ⟨C,hC⟩ := hK.elim_directed_cover U hOpen hCover
    (fun C D => ⟨max C D,hMono (le_max_left _ _),hMono (le_max_right _ _)⟩)
  exact ⟨C,fun x hx => interior_subset (hC hx.1) hx.2⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.compact_restricted_norm_bound_of_local
