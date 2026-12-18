import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitICurvedRoot
import Mathlib.Topology.Order.IntermediateValue

namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation CurvedRoot
noncomputable section

/-- The same actual stopped-contour PARENTS, with one auxiliary K
edge. The added edge is not a D operator index. -/
def d8StoppedParentWithAuxCut {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (b : ℝ) (χ : ℝ→ℝ) :
    Option (D8StoppedContourIndex ι)→Set ℂ
  | none => curvedCut b χ
  | some j => (d8StoppedContourSource E M j).closedSource

/-- The actual D parent-contact receipt plus the separate auxiliary K
contacts give a finite list of precisely the needed exceptional
heights. No artificial K term enters the native cell sum. -/
theorem d8_stopped_actual_auxiliary_contact_heights
    {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    {b : ℝ} {χ : ℝ→ℝ} {N NK : Set ℂ}
    (hN : N.Finite) (hNK : NK.Finite)
    (hParent : ∀ i j, i≠j →
      (d8StoppedContourSource E M i).closedSource ∩
        (d8StoppedContourSource E M j).closedSource ⊆ N)
    (hCut : curvedCut b χ ∩
      ((⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)) ⊆ NK) :
    let Heights := Complex.im '' (N∪NK)
    Heights.Finite ∧
    ∀ i j, i≠j → ∀ z ∈ d8StoppedParentWithAuxCut E M b χ i ∩
      d8StoppedParentWithAuxCut E M b χ j, z.im∈Heights := by
  intro Heights
  have hU := d8StoppedContour_closedSources_eq E M Lip hLip
  have hinc (i : D8StoppedContourIndex ι) : (d8StoppedContourSource E M i).closedSource ⊆
      ((⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ bank, Lip bank)) := by
    intro z hz
    rw [← hU]
    exact mem_iUnion_of_mem i hz
  refine ⟨(hN.union hNK).image Complex.im,?_⟩
  intro i j hij z hz
  refine ⟨z,?_,rfl⟩
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => exact Or.inr (hCut ⟨hz.1,hinc j hz.2⟩)
  | some i =>
    cases j with
    | none => exact Or.inr (hCut ⟨hz.2,hinc i hz.1⟩)
    | some j =>
      have h : i≠j := fun hh => hij (congrArg Option.some hh)
      exact Or.inl (hParent i j h hz)

/-- The sign between two height graphs cannot change on a band
without a shared physical point. This is useful also for pieces
cut from a single injective parent by critical-height events. -/
theorem strict_height_graph_order_persists
    {a b ya : ℝ} {f g : ℝ→ℝ}
    (ha : ya∈Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hNo : ∀ y∈Ioo a b, f y≠g y) (hAt : f ya<g ya) :
    ∀ y∈Ioo a b, f y<g y := by
  have hCon : IsPreconnected (Ioo a b) := (convex_Ioo a b).isPreconnected
  intro y hy
  by_contra! hBad
  obtain ⟨x,hx,he⟩ := hCon.intermediate_value ha hy (hf.sub hg)
    (show (0:ℝ)∈Icc (f ya-g ya) (f y-g y) from
      ⟨sub_nonpos.mpr hAt.le,sub_nonneg.mpr hBad⟩)
  exact hNo x hx (sub_eq_zero.mp he)

/-- On any band avoiding the actual finite contact heights, two
edges living on DISTINCT true/auxiliary parents keep their strict
horizontal order. This does not require them to have a shared
native parameter. -/
theorem d8_stopped_actual_two_height_graphs_keep_order
    {ι : Type*} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) {b : ℝ} {χ : ℝ→ℝ}
    {Heights : Set ℝ}
    (hContacts : ∀ i j, i≠j → ∀ z ∈ d8StoppedParentWithAuxCut E M b χ i ∩
      d8StoppedParentWithAuxCut E M b χ j, z.im∈Heights)
    {i j : Option (D8StoppedContourIndex ι)} (hij : i≠j)
    {a₀ b₀ ya : ℝ} {f g : ℝ→ℝ} (ha : ya∈Ioo a₀ b₀)
    (hGap : Disjoint (Ioo a₀ b₀) Heights)
    (hf : ContinuousOn f (Ioo a₀ b₀)) (hg : ContinuousOn g (Ioo a₀ b₀))
    (hFp : ∀ y∈Ioo a₀ b₀, cartPoint (f y) y∈d8StoppedParentWithAuxCut E M b χ i)
    (hGp : ∀ y∈Ioo a₀ b₀, cartPoint (g y) y∈d8StoppedParentWithAuxCut E M b χ j)
    (hAt : f ya<g ya) : ∀ y∈Ioo a₀ b₀, f y<g y := by
  apply strict_height_graph_order_persists ha hf hg _ hAt
  intro y hy he
  have h := hContacts i j hij (cartPoint (f y) y)
    ⟨hFp y hy,by simpa only [he] using hGp y hy⟩
  exact (Set.disjoint_left.mp hGap hy) (by simpa only [cartPoint_im] using h)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8_stopped_actual_auxiliary_contact_heights
#print axioms Nuttall.DeficitI.strict_height_graph_order_persists
#print axioms Nuttall.DeficitI.d8_stopped_actual_two_height_graphs_keep_order
