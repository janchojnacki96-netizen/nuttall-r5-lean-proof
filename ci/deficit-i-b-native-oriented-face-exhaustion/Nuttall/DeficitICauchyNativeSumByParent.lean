import Nuttall.DeficitICauchyNativeArcRefinementIntegral

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped BigOperators
noncomputable section

open CauchyPhysicalNativeCells

/-- The native global sum used by D can be grouped by its actual parent
index. The coefficient is the existing parent orientation, copied to
each physical child by the Sigma index; there is no insertion of K. -/
theorem CauchyPhysicalNativeCells.sum_apply_group_by_parent
    {ι : Type*} [Fintype ι] {P : ι → CauchyAnalyticSource}
    (R : ∀ p, CauchyPhysicalNativeCells (P p))
    (σ : ι → ℂ) (f : Index R → CauchyArcL2) (z : ℂ) :
    (∑ i : Index R, (physicalSource R i).apply (σ i.1) (f i) z) =
      ∑ p : ι, ∑ i : Fin (R p).count, ((R p).source i).apply (σ p) (f ⟨p,i⟩) z := by
  rw [Fintype.sum_sigma] <;> rfl

/-- The parent-level exact integral for the native global Cauchy row.
Each parent is a left/right physical face jump, already multiplied
by its own D contour orientation. The per-parent identities cover the
finite clipped arclength subdivisions and untouched (possibly infinite)
frame parents; no global analytic residue is presumed. -/
theorem CauchyPhysicalNativeCells.sum_apply_eq_parent_values
    {ι : Type*} [Fintype ι] {P : ι → CauchyAnalyticSource}
    (R : ∀ p, CauchyPhysicalNativeCells (P p))
    (σ : ι → ℂ) (f : Index R → CauchyArcL2) (z : ℂ) (J : ι → ℂ)
    (hJ : ∀ p : ι, (∑ i : Fin (R p).count,
      ((R p).source i).apply (σ p) (f ⟨p,i⟩) z)=J p) :
    (∑ i : Index R, (physicalSource R i).apply (σ i.1) (f i) z)=∑ p, J p := by
  rw [sum_apply_group_by_parent]
  exact Finset.sum_congr rfl (fun p _ => hJ p)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyPhysicalNativeCells.sum_apply_group_by_parent
#print axioms Nuttall.DeficitI.CauchyPhysicalNativeCells.sum_apply_eq_parent_values
