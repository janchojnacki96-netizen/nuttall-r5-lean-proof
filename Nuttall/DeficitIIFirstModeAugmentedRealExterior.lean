import Nuttall.DeficitIIFirstModeRefinedAugmentedCarrier
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitID10ActualStoppedExteriorTail

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Bornology Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology
noncomputable section

/-- The extra chart edges of the square-band construction do not meet
the positive real tail. The native source remains exactly stop.Sasm;
no new jump is assigned to the artificial edges. -/
theorem firstMode_eventually_real_off_augmented_stopped_carrier
    (stop : D10ActualStoppedContour)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (stop.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    {a b : ℝ} {χ : ℝ → ℝ}
    (hTip : ∀ t : Bool, (stop.E t).chart.tip = cartPoint a (if t then b else -b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) stop.Q.C₁ (stop.E tip).ρ ∩ ball (stop.E tip).chart.tip (stop.E tip).ρ)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ tip, stop.Q.C₁*(stop.E tip).ρ ≤ S tip) :
    ∀ᶠ x : ℝ in atTop, (x:ℂ) ∉ ⋃ i, d8AugmentedHeightParentCarrier stop.E stop.N stop.R D stop.Q.C₁ b χ i := by
  have hn : (⋃ i, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents stop.E stop.N stop.R) i).closedSource) = stop.Sasm := by
    rw [CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents stop.E stop.N stop.R),
      d8StoppedContour_closedSources_eq stop.E stop.N stop.Lip stop.hLip, ← stop.hSasm]
  rw [← firstMode_refined_bad_eq_augmented_height_carrier stop.E stop.N stop.R
    D stop.Lip stop.hLip hTip stop.hOut hEnds hAxis, hn]
  obtain ⟨X,_,hTail,_⟩ := d8ActualStoppedContour_positive_real_exterior_tail
    stop.E stop.N stop.R stop.Lip stop.hLip stop.hOut hχ stop.hSasm
  have hC := (d8InternalAirySectorInterfaces_isCompact (D false) (hCut false)).union
    (d8InternalAirySectorInterfaces_isCompact (D true) (hCut true))
  obtain ⟨Y,hY⟩ := isBounded_iff_forall_norm_le.mp hC.isBounded
  filter_upwards [eventually_ge_atTop X,eventually_gt_atTop Y,eventually_gt_atTop a] with x hx hy ha
  have hT := (hTail x hx).1
  rintro ((hs|hs)|hu)
  · exact hT (Or.inl hs)
  · rw [physicalMomentPoint_range_eq hEnds] at hs
    rcases hs with hk|hr
    · exact hT (Or.inr (Or.inr hk))
    · have hEq : x=a := by simpa only [Complex.ofReal_re] using hr.1
      exact (ne_of_gt ha) hEq
  · have hh := (Complex.re_le_norm (x:ℂ)).trans (hY _ hu)
    rw [Complex.ofReal_re] at hh
    exact (not_le_of_gt hy) hh

end
end Nuttall.DeficitII
