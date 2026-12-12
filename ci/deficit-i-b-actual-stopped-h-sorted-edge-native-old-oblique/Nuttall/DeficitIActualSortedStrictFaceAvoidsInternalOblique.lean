import Nuttall.DeficitIActualAugmentedSortedEdgeIsolation
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces
import Nuttall.DeficitIActualInternalAiryAxisClippedParam

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar TruncatedDeformation
open scoped Topology
noncomputable section

/-- An ordinary strict adjacent sorted face does not hit either
same-chart model oblique. Exact angle equality would give membership
in the actual clipped internal axis, hence in the augmented contour,
contradicting the local sorted edge isolation. No transverse sign
or one-sided monotonic angular choice is needed. -/
theorem actual_sorted_strict_face_eventually_avoids_chart_oblique
    (E : Bool→CauchyLensEndpointAssemblyData) (F : Bool→ℂ→ℂ)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ b : ℝ) (χ : ℝ→ℝ) (tip bank west : Bool)
    {m : ℕ} (X : Fin m → ℝ → ℝ) (i : Fin m)
    {lo hi : ℝ} {w : ℂ} (hy : w.im∈Ioo lo hi) (hw : w.re=X i w.im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrder : ∀ y∈Ioo lo hi, StrictMono (fun j => X j y))
    (hdhi : 0<dhi tip) (hC : 2*dhi tip≤C₁)
    (hR : (E tip).ρ ≤ r tip) (hS : 0≤S tip) :
    let carrier := ⋃ j, d8AugmentedHeightParentCarrier E M R D C₁ b χ j
    let side := {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ᶠ z in 𝓝 w, z∈closedBall (E tip).chart.tip (E tip).ρ ∧
      F tip z ∈ closedBall (0:ℂ) (S tip) ∧ F tip z=L tip (z-(E tip).chart.tip)) →
    ∀ᶠ z in 𝓝[side] w, (F tip z).arg ≠ (if bank then 2*Real.pi/3 else -(2*Real.pi/3)) := by
  intro carrier side hFib hGuard
  have hIso := actual_augmented_sorted_height_edge_locally_isolated E M R D C₁ b χ
    X i hy hw hCont hOrder hFib
  filter_upwards [hIso.filter_mono (nhdsWithin_le_nhds (s:=side)),
    hGuard.filter_mono (nhdsWithin_le_nhds (s:=side)),
    (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[side] w, z∈side)] with z hz hg hs
  intro he
  have hm : L tip (z-(E tip).chart.tip)∈closedBall (0:ℂ) (S tip) := by
    rw [←hg.2.2]
    exact hg.2.1
  have ha : (L tip (z-(E tip).chart.tip)).arg =
      (if bank then 2*Real.pi/3 else -(2*Real.pi/3)) := by
    rw [←hg.2.2]
    exact he
  have hh := d8ActualObliqueModelAxis_admission (D tip)
    (E tip).ρ_pos hdhi hC hR hS bank hg.1 hm ha
  have hf : z∈carrier := by
    have hi : z∈d8AugmentedHeightParentCarrier E M R D C₁ b χ
        (Sum.inr (some (Sum.inr (tip,some bank)))) := by
      change z∈d8InternalAiryUnitAxis (D tip) (actualInternalAiryDirection (Sum.inr bank)) C₁ (E tip).ρ
      rw [d8InternalAiryOblique_eq_unitAxis] at hh
      exact hh
    exact mem_iUnion_of_mem (Sum.inr (some (Sum.inr (tip,some bank)))) hi
  have hEq := hz.2 hf
  change (if west then z.re<X i z.im else X i z.im<z.re) at hs
  rw [hEq] at hs
  cases west <;> exact (lt_irrefl _) hs

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_sorted_strict_face_eventually_avoids_chart_oblique
