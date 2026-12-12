import Nuttall.DeficitIActualAugmentedOrderedHeightBand
import Nuttall.DeficitIActualStoppedNativeFixedHorizontalFrame

namespace Nuttall.DeficitI
open Complex Set Filter Metric CurvedRoot TruncatedDeformation
open scoped Topology

/-- A single eventually available symmetric physical frame includes
every augmented row, not just the D9 native carrier. The old short
vertical has exactly real coordinate a; the actual internal axes
are clipped to their true endpoint disks. -/
theorem actual_augmented_height_carrier_eventually_inside_square_walls
    (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool→ℂ→ℂ} {r S dlo dhi K : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ) {a b : ℝ} {χ : ℝ→ℝ} (Lip : Bool→Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier E false bank ∪ d8StoppedCollarCarrier E true bank) ∪
        ⋃ j, (M bank j).closedSource))
    (hLipC : ∀ bank, IsCompact (Lip bank))
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hAxis : ∀ tip, (E tip).o.re=0) (hTip : ∀ tip, (E tip).chart.tip.re=a) (pole : ℂ) :
    ∀ᶠ T : ℝ in atTop, -T<pole.re ∧ pole.re<T ∧
      ∀ z∈⋃ j, d8AugmentedHeightParentCarrier E M R D C₁ b χ j,
        -T<z.re ∧ z.re<T := by
  obtain ⟨xL,xR,haL,haR,hzL,hzR,hStrip⟩ :=
    actual_stopped_native_carrier_has_fixed_horizontal_frame E M R Lip hLip hLipC hχ hAxis hTip pole
  let B := max (max (-xL) xR) (|a|+max (E false).ρ (E true).ρ)
  filter_upwards [eventually_gt_atTop B] with T hT
  have hL : -T < xL := by
    have hh : -xL < T := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hT)
    linarith only [hh]
  have hR : xR<T := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hT)
  refine ⟨hL.trans hzL,hzR.trans hR,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  have hAux (tip : Bool) (hNear : ‖z-(E tip).chart.tip‖≤(E tip).ρ) : -T<z.re ∧ z.re<T := by
    have hr := Complex.abs_re_le_norm (z-(E tip).chart.tip)
    rw [Complex.sub_re,hTip tip] at hr
    have hAbs : |z.re|≤ |a|+(E tip).ρ := by
      calc
        _ = |a+(z.re-a)| := by congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := add_le_add (le_refl |a|) (hr.trans hNear)
    have hup : (E tip).ρ ≤ max (E false).ρ (E true).ρ := by
      cases tip
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hm : |a|+(E tip).ρ ≤ B := (add_le_add (le_refl |a|) hup).trans (le_max_right _ _)
    exact abs_lt.mp ((hAbs.trans hm).trans_lt hT)
  rcases j with i|j
  · have hj' : z∈(CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) i).closedSource := hj
    have hh := hStrip z (Or.inl (mem_iUnion_of_mem i hj'))
    exact ⟨hL.trans hh.1,hh.2.trans hR⟩
  · rcases j with _|j
    · have hj' : z∈curvedCut b χ := hj
      have hh := hStrip z (Or.inr hj')
      exact ⟨hL.trans hh.1,hh.2.trans hR⟩
    · rcases j with tip|⟨tip,k⟩
      · change z∈actualOriginalVerticalDiskPiece E tip at hj
        obtain ⟨v,_,rfl⟩ := hj
        have hEq : ((E tip).chart.tip+(E tip).o*(v:ℂ)).re=a := by
          simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
            hAxis tip,hTip tip,zero_mul,mul_zero,sub_zero,add_zero]
        rw [hEq]
        exact ⟨hL.trans haL,haR.trans hR⟩
      · change z ∈ d8InternalAiryUnitAxis (D tip)
          (actualInternalAiryDirection (actualAuxAiryDirection k)) C₁ (E tip).ρ at hj
        exact hAux tip (by simpa only [mem_closedBall,dist_eq_norm] using hj.2)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_augmented_height_carrier_eventually_inside_square_walls
