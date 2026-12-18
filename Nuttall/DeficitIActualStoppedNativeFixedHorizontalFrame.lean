import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Nuttall.DeficitICauchyDirectedStoppedContour
import Nuttall.DeficitICurvedGraphComplement
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot
open CurvedGraphComplement
noncomputable section

/-- Fix the two vertical sides once for all height slabs and all
common strips about event levels. Actual finite opened lips and circles
are bounded; only the true vertical rays are unbounded, and their
abscissae are exactly the real tip coordinate. The K fill is used as
an auxiliary geometric edge, never as a D9 operator source. -/
theorem actual_stopped_native_carrier_has_fixed_horizontal_frame
    {ι : Type*} [Fintype ι] (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    (hLipC : ∀ k, IsCompact (Lip k))
    {a b : ℝ} {χ : ℝ→ℝ} (hχ : ContinuousOn χ (Icc (-b) b))
    (hAxis : ∀ k, (E k).o.re=0) (hTip : ∀ k, (E k).chart.tip.re=a)
    (w : ℂ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Carrier := (⋃ j, (A j).closedSource) ∪ curvedCut b χ
    ∃ xL xR : ℝ, xL<a ∧ a<xR ∧ xL<w.re ∧ w.re<xR ∧
      ∀ z∈Carrier, xL<z.re ∧ z.re<xR := by
  intro A Carrier
  let Cir := fun tip => {z : ℂ | ‖z-(E tip).chart.tip‖=(E tip).ρ}
  let CompactPart := ((Lip false ∪ Lip true) ∪ (Cir false ∪ Cir true)) ∪ curvedCut b χ
  have hCir (tip : Bool) : IsCompact (Cir tip) := by
    have he : Cir tip = sphere (E tip).chart.tip (E tip).ρ := by
      ext z
      change (‖z-(E tip).chart.tip‖=(E tip).ρ) ↔ z∈sphere (E tip).chart.tip (E tip).ρ
      rw [mem_sphere,dist_eq_norm]
    rw [he]
    exact isCompact_sphere _ _
  have hK : IsCompact (curvedCut b χ) := by
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hχ
  have hCP : IsCompact CompactPart :=
    (((hLipC false).union (hLipC true)).union ((hCir false).union (hCir true))).union hK
  obtain ⟨B,hB⟩ := hCP.exists_bound_of_continuousOn (Complex.continuous_re.continuousOn :
    ContinuousOn Complex.re CompactPart)
  let C : ℝ := max |a| (max |w.re| B) + 1
  have hA : |a|<C := lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)
  have hW : |w.re|<C :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_of_pos_right _ zero_lt_one)
  have hCompPart (z : ℂ) (hz : z∈CompactPart) : |z.re|<C := by
    have hBz : |z.re|≤B := by simpa only [Real.norm_eq_abs] using hB z hz
    exact (hBz.trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      (lt_add_of_pos_right _ zero_lt_one)
  have hCarrier : Carrier =
      ((⋃ tip, d8StoppedCircleRayCarrier E tip) ∪ (⋃ k, Lip k)) ∪ curvedCut b χ := by
    change (⋃ j, (A j).closedSource) ∪ curvedCut b χ = _
    rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M R)]
    change (⋃ k, (d8StoppedContourSource E M k).closedSource) ∪ curvedCut b χ = _
    rw [d8StoppedContour_closedSources_eq E M Lip hLip]
  have hRay (tip : Bool) (s : ℝ) : ((E tip).outRay s).re=a := by
    simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,Complex.mul_re,hAxis,hTip]
  refine ⟨-C,C,(abs_lt.mp hA).1,(abs_lt.mp hA).2,(abs_lt.mp hW).1,(abs_lt.mp hW).2,?_⟩
  intro z hz
  rw [hCarrier] at hz
  apply abs_lt.mp
  rcases hz with (hz|hz)|hz
  · obtain ⟨tip,ht⟩ := mem_iUnion.mp hz
    rcases ht with ht|⟨s,_,rfl⟩
    · cases tip
      · exact hCompPart z (Or.inl (Or.inr (Or.inl ht)))
      · exact hCompPart z (Or.inl (Or.inr (Or.inr ht)))
    · rw [hRay]
      exact hA
  · obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    cases k
    · exact hCompPart z (Or.inl (Or.inl (Or.inl hk)))
    · exact hCompPart z (Or.inl (Or.inl (Or.inr hk)))
  · exact hCompPart z (Or.inr hz)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_native_carrier_has_fixed_horizontal_frame
