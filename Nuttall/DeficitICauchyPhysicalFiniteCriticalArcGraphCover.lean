import Nuttall.DeficitIStrictHeightOnCriticalGap
import Nuttall.DeficitICauchyPhysicalMonotoneHeightGraph
import Mathlib.Data.Finset.Max

namespace Nuttall.DeficitI
open Complex Set
open scoped Interval
noncomputable section

/-- Finite event coordinates determine the actual adjacent gap
around a non-event coordinate. Same finite set is used throughout. -/
theorem physical_finite_events_adjacent_gap
    (S : Finset ℝ) {a b t : ℝ} (ha : a∈S) (hb : b∈S)
    (ht : t ∈ Ioo a b) (hOff : t∉S) :
    ∃ l r : ℝ, l∈S ∧ r∈S ∧ t∈Ioo l r ∧
      Disjoint (Ioo l r) (S : Set ℝ) := by
  classical
  let Sl := S.filter (fun y => y<t)
  let Sr := S.filter (fun y => t<y)
  have hl : Sl.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,ht.1⟩⟩
  have hr : Sr.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,ht.2⟩⟩
  let l := Sl.max' hl
  let r := Sr.min' hr
  have hMl := Finset.mem_filter.mp (Sl.max'_mem hl)
  have hMr := Finset.mem_filter.mp (Sr.min'_mem hr)
  refine ⟨l,r,hMl.1,hMr.1,⟨hMl.2,hMr.2⟩,Set.disjoint_left.mpr ?_⟩
  intro y hy hyS
  rcases lt_trichotomy y t with h|h|h
  · exact hy.1.not_ge (Sl.le_max' y (Finset.mem_filter.mpr ⟨hyS,h⟩))
  · exact hOff (h ▸ hyS)
  · exact hy.2.not_ge (Sr.min'_le y (Finset.mem_filter.mpr ⟨hyS,h⟩))

/-- Exact finite graph-piece cover of an actual parameter arc with
finitely many horizontal tangencies. Events are endpoints and
ACTUAL critical parameters. Each non-event actual point belongs
to a gap from the same finite atlas, and its physical height
graph is reconstructed rather than assumed. -/
theorem physical_finite_critical_arc_graph_cover
    {a b : ℝ} {γ : ℝ→ℂ} (hab : a≤b)
    (hc : ContinuousOn γ (Icc a b))
    (hD : ContinuousOn (deriv (fun t => (γ t).im)) (Ioo a b))
    (hFin : (Icc a b ∩ (deriv (fun t => (γ t).im)) ⁻¹' {0}).Finite) :
    ∃ S : Finset ℝ, a∈S ∧ b∈S ∧ (∀ s∈S, s∈Icc a b) ∧
      (∀ t∈Ioo a b, t∉S →
        ∃ l r : ℝ, l∈S ∧ r∈S ∧ t∈Ioo l r ∧ Disjoint (Ioo l r) (S : Set ℝ)) ∧
      ∀ l∈S, ∀ r∈S, l<r → Disjoint (Ioo l r) (S : Set ℝ) →
        (∀ t∈Ioo l r, deriv (fun x => (γ x).im) t≠0) ∧
        let T := uIcc (γ l).im (γ r).im
        ∃ inv : ℝ→ℝ,
          ContinuousOn inv T ∧
          (∀ y∈T, inv y∈Icc l r ∧ (γ (inv y)).im=y) ∧
          (∀ s∈Icc l r, (γ s).im∈T ∧ inv (γ s).im=s) ∧
          γ '' Icc l r = {z : ℂ | z.im∈T ∧ z.re=(γ (inv z.im)).re} := by
  classical
  let K := Icc a b ∩ (deriv (fun t => (γ t).im)) ⁻¹' {0}
  let S := insert a (insert b hFin.toFinset)
  have ha : a∈S := Finset.mem_insert_self _ _
  have hb : b∈S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hSub (s : ℝ) (hs : s∈S) : s∈Icc a b := by
    change s∈insert a (insert b hFin.toFinset) at hs
    rcases Finset.mem_insert.mp hs with h|h
    · exact h.symm ▸ (show a∈Icc a b from ⟨le_rfl,hab⟩)
    · rcases Finset.mem_insert.mp h with h|h
      · exact h.symm ▸ (show b∈Icc a b from ⟨hab,le_rfl⟩)
      · exact (show s∈K from hFin.mem_toFinset.mp h).1
  refine ⟨S,ha,hb,hSub,(fun _ ht hOff => physical_finite_events_adjacent_gap S ha hb ht hOff),?_⟩
  intro l hl r hr hlr hGap
  have hL := hSub l hl
  have hR := hSub r hr
  have hC : ContinuousOn γ (Icc l r) := hc.mono (Icc_subset_Icc hL.1 hR.2)
  have hCim : ContinuousOn (fun x => (γ x).im) (Icc l r) :=
    Complex.continuous_im.comp_continuousOn hC
  have hN (x : ℝ) (hx : x∈Ioo l r) : deriv (fun t => (γ t).im) x≠0 := by
    intro hx0
    have hK : x∈K := ⟨⟨hL.1.trans hx.1.le,hx.2.le.trans hR.2⟩,hx0⟩
    have hS : x∈S := Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (hFin.mem_toFinset.mpr hK))
    exact (Set.disjoint_left.mp hGap hx) hS
  have hMono := strict_height_on_each_critical_gap hCim
    (hD.mono (Ioo_subset_Ioo hL.1 hR.2)) hN
  exact ⟨hN,physical_monotone_height_piece_graph hlr.le hC hMono⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_finite_events_adjacent_gap
#print axioms Nuttall.DeficitI.physical_finite_critical_arc_graph_cover
