import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts
import Nuttall.DeficitID10NativeClosedInternalProbeAvoidance
import Nuttall.DeficitICauchyNativeHorizontalEventProbes
import Mathlib.Analysis.Normed.Group.Bounded

/-! Actual D10 internal-probe receipt: the original contour is unchanged,
and neither the compact sector/cut interfaces nor the finite clipped
horizontal events become new Cauchy sources. The same existing sequence
and both original native orientation signs are used. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory Metric
open CurvedRoot RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open scoped Topology

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem exists_actualD10_normal_probes_miss_internal_and_events
    (C E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ η>0, ∀ (P : PhaseParameterVector) (X : ℝ), P∈saddleParamDomain C E₀ →
      RightAnchor C E₀ X →
      ∀ (E : Bool → CauchyLensEndpointAssemblyData),
        (∀ tip, (E tip).chart.tip=d8CircleCenter (P 0) (P 1) tip) →
        (∀ tip, (E tip).o=(if tip then Complex.I else -Complex.I)) →
        (∀ tip, (E tip).ρ≤η) →
      ∀ (N : D10NativeParentFamily) (R : D8StoppedArcRefinement N)
        (q ρ β : ℝ) (Sasm : Set ℂ) (H : ℂ→D8Row),
      ∀ (W : D10NativeBoundaryData E N R q ρ β Sasm H)
        (L : Bool→ℂ→ℂ) (r S dlo dhi K C₁ : ℝ)
        (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K),
      let χ := closedZeroCoordinate (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) X
      ContinuousOn χ (Icc (-(P 1)) (P 1)) →
      Disjoint (E true).closedEnvelope (E false).closedEnvelope →
      0<dhi → 2*dhi≤C₁ → (∀ tip, C₁*(E tip).ρ≤S) →
      (∀ bank, Disjoint (d8StoppedNativeBankCarrier E N bank) (curvedCut (P 1) χ)) →
      (∀ bank tip z, z∈d8StoppedNativeBankCarrier E N bank →
        (E tip).ρ≤‖z-(E tip).chart.tip‖) →
      ∀ (Y : Finset ℝ) (Xcut : ℝ) i, ∀ᵐ s ∂volume.restrict (d10StoppedSource E N R i).support,
        ∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ᶠ n in atTop,
          d10StoppedProbe W.circle W.kind τ (W.κ n) i s∉
            d8ActualCompactInternalInterfaces E D C₁ (P 1) χ ∪ cauchyHorizontalEventExceptions Y Xcut := by
  obtain ⟨η,hη,hK⟩ := exists_actualStoppedArc_curvedCut_finite_contacts C E₀ hE₀
  refine ⟨η,hη,?_⟩
  intro P X hP hX E hTip hV hρSmall N R q ρ β Sasm H W L r S dlo dhi K C₁ D χ hχ hFrames hdhi hC hCut
    hLipCut hLipRadius Y Xcut i
  let J := d8ActualCompactInternalInterfaces E D C₁ (P 1) χ
  have hJ : IsClosed J := (d8ActualCompactInternalInterfaces_isCompact E D hχ hCut).isClosed
  have hF (j : D8StoppedArcIndex E N R) :
      ((d10StoppedSource E N R j).closedSource ∩ J).Finite := by
    change ((d10StoppedSource E N R j).closedSource ∩
      d8ActualCompactInternalInterfaces E D C₁ (P 1) χ).Finite
    rw [d8ActualCompactInternalInterfaces,inter_union_distrib_left]
    have hKj := hK P X hP hX E hTip hV hρSmall N R hLipCut j
    have hSj := d8ActualStoppedArc_internalSectors_finite_contacts E N R D
      hFrames hdhi hC hCut hLipRadius j
    exact hKj.union hSj
  have hs := W.normal_probes_miss_closed_internal_of_finite_contacts hJ hF i
  have hy := W.normal_probes_miss_horizontal_events Y Xcut i
  filter_upwards [hs,hy] with s hs hy
  intro τ hτ
  filter_upwards [hs τ hτ,hy τ hτ] with n hJ' hY'
  exact fun h => h.elim hJ' hY'

/-- The positive real terminal tail escapes the compact physical internal
arcs and all clipped event lines, even when zero itself is an event. -/
theorem d8ActualInternalAndEventExceptions_eventually_real_exterior
    (E : Bool → CauchyLensEndpointAssemblyData) {L : Bool→ℂ→ℂ}
    {r S dlo dhi K C₁ b : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) r S dlo dhi K)
    {χ : ℝ→ℝ} (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ tip, C₁*(E tip).ρ≤S) (Y : Finset ℝ) (Xcut : ℝ) :
    ∀ᶠ x : ℝ in atTop, (x:ℂ)∉
      d8ActualCompactInternalInterfaces E D C₁ b χ ∪ cauchyHorizontalEventExceptions Y Xcut := by
  have hCompact := d8ActualCompactInternalInterfaces_isCompact E D hχ hCut
  obtain ⟨A,hA⟩ := isBounded_iff_forall_norm_le.mp hCompact.isBounded
  filter_upwards [eventually_gt_atTop (max 0 (max A Xcut))] with x hx
  have hx₀ : 0<x := (le_max_left 0 (max A Xcut)).trans_lt hx
  have hxA : A<x := ((le_max_left A Xcut).trans (le_max_right 0 (max A Xcut))).trans_lt hx
  have hxX : Xcut<x := ((le_max_right A Xcut).trans (le_max_right 0 (max A Xcut))).trans_lt hx
  rintro (hJ|hY)
  · have hn := hA (x:ℂ) hJ
    rw [Complex.norm_of_nonneg hx₀.le] at hn
    exact hxA.not_ge hn
  · have hle : x≤Xcut := by simpa only [Complex.ofReal_re] using hY.2
    exact hxX.not_ge hle

end
end Nuttall.DeficitI
