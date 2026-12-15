import Nuttall.DeficitIIFirstModeInternalAiryHorizontalFibres
import Nuttall.DeficitIActualStoppedNativeHorizontalFibreFinite

namespace Nuttall.DeficitI
open Complex Set MeasureTheory TruncatedDeformation LensCommonCollar
noncomputable section

/-- The extra exceptions to the signed native slice are still finite
at an event height: the original Mellin source and both true
Airy interface families. The native fibres are from the same
refined indexed stopped contour. -/
theorem actual_stopped_native_source_and_interfaces_finite_horizontal_fibre
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi σ : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip) Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (σ tip))
    (hZ : ∀ tip, (E tip).chart.Z = (D tip).Z) (hR : ∀ tip, (E tip).chart.R = Q.S)
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hCut : ∀ tip, Q.C₁*(E tip).ρ < Q.S)
    (hSeed : ∀ (tip k : Bool), ∃ t : ℝ, t ∈ Ioo (-(E tip).chart.R) (E tip).chart.R ∧
      ((E tip).chart.velocity k t).im ≠ 0)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (a b y : ℝ) (χ : ℝ → ℝ) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    (∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({y}:Set ℝ)).Finite) →
    ({x : ℝ | cartPoint x y ∈ ((⋃ j, (A j).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)}).Finite := by
  intro A hF
  have hn := actual_stopped_native_closed_horizontal_fibre_finite E M R hOut y hF
  have hi (tip : Bool) :=
    actual_internalAiry_horizontal_fibre_finite (E tip) Q (D tip) (C tip) (hZ tip) (hR tip)
      hSmall (hCut tip) (hSeed tip) y
  let p := physicalMomentPoint a b χ
  have hP : ({x : ℝ | cartPoint x y ∈ range p}).Finite := by
    apply (finite_singleton (p y).re).subset
    rintro x ⟨s,hs⟩
    have him : (p s).im = s := by unfold p physicalMomentPoint; split <;> exact cartPoint_im _ _
    have hy := congrArg Complex.im hs
    rw [him,cartPoint_im] at hy
    subst s
    exact mem_singleton_iff.mpr (by simpa only [cartPoint_re] using (congrArg Complex.re hs).symm)
  exact (hn.union hP).union ((hi false).union (hi true))

end
end Nuttall.DeficitI
