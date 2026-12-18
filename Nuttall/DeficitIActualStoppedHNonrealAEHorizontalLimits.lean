import Nuttall.DeficitIActualInternalAiryInterfacesHorizontalFinite
import Nuttall.DeficitIActualStoppedNativeHorizontalFibreFinite
import Nuttall.DeficitICauchyActualStoppedH

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot LensCommonCollar
open scoped Topology
noncomputable section

/-- Finite horizontal bad set for the genuine native contour, original
source, and both finite internal Airy curve systems. -/
theorem actual_native_and_internalAiry_horizontal_bad_finite
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    {L F F₁ F₂ : Bool→ℂ→ℂ} {σ dlo dhi : Bool→ℝ} {a b y : ℝ} (χ : ℝ→ℝ)
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (σ t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ < Q.S)
    (hSeed : ∀ t k : Bool, ∃ r : ℝ, r∈Ioo (-(E t).chart.R) (E t).chart.R ∧
        ((E t).chart.velocity k r).im≠0) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    (∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({y}:Set ℝ)).Finite) →
    {x : ℝ | cartPoint x y∈((⋃ j, (A j).closedSource) ∪ range (physicalMomentPoint a b χ)) ∪
      (d8InternalAirySectorInterfaces (D false) Q.C₁ (E false).ρ ∪
        d8InternalAirySectorInterfaces (D true) Q.C₁ (E true).ρ)}.Finite := by
  intro A hF
  have hN : {x : ℝ | cartPoint x y∈⋃ j, (A j).closedSource}.Finite :=
    actual_stopped_native_closed_horizontal_fibre_finite E M R hOut y hF
  let P := physicalMomentPoint a b χ
  have hP : {x : ℝ | cartPoint x y∈range P}.Finite := by
    apply (finite_singleton (P y).re).subset
    intro x hx
    obtain ⟨t,ht⟩ := hx
    have him : (P t).im=t := by unfold P physicalMomentPoint; split <;> exact cartPoint_im _ _
    have he := congrArg Complex.im ht
    rw [him,cartPoint_im] at he
    subst t
    exact mem_singleton_iff.mpr (by simpa only [cartPoint_re] using (congrArg Complex.re ht).symm)
  have hI (t : Bool) : {x : ℝ | cartPoint x y∈d8InternalAirySectorInterfaces (D t) Q.C₁ (E t).ρ}.Finite :=
    actual_internalAirySectorInterfaces_horizontal_finite (y:=y) (E t) Q (D t) (C t)
      (hZ t) (hRadius t) (hCut t) (hSeed t)
  apply ((hN.union hP).union ((hI false).union (hI true))).subset
  intro x hx
  simpa only [Set.mem_union,Set.mem_setOf_eq] using hx

/-- At a given nonreal-event height, the genuine stopped carrier, the
original one-point source fibre, and both sets of true internal Airy
interfaces can all be discarded together. This uses the *horizontal*
fibre of each interface, not a native/interface intersection. -/
theorem actual_native_and_internalAiry_horizontal_ae_clear
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool→D8StoppedLipParent→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (hOut : ∀ t : Bool, (E t).o=if t then I else -I)
    {L F F₁ F₂ : Bool→ℂ→ℂ} {σ dlo dhi : Bool→ℝ} {a b y : ℝ} (χ : ℝ→ℝ)
    (D : ∀ t : Bool, PhysicalEndpointInverseCertificate (E t).chart.tip (L t) Q.R Q.S (dlo t) (dhi t) Q.K)
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (D t).Z (D t).Z₁ (σ t))
    (hZ : ∀ t : Bool, (E t).chart.Z=(D t).Z)
    (hRadius : ∀ t : Bool, (E t).chart.R=Q.S)
    (hCut : ∀ t : Bool, Q.C₁*(E t).ρ < Q.S)
    (hSeed : ∀ t k : Bool, ∃ r : ℝ, r∈Ioo (-(E t).chart.R) (E t).chart.R ∧
        ((E t).chart.velocity k r).im≠0) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    (∀ j, ((A j).support ∩ (fun s => ((A j).point s).im) ⁻¹' ({y}:Set ℝ)).Finite) →
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      cartPoint x y∉(⋃ j, (A j).closedSource) ∪ range (physicalMomentPoint a b χ) ∧
      ∀ t : Bool, cartPoint x y∉d8InternalAirySectorInterfaces (D t) Q.C₁ (E t).ρ := by
  intro A hF
  have hN := actual_stopped_native_source_horizontal_ae_clear E M R hOut a b y χ hF
  have hB (t : Bool) : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      cartPoint x y ∉ d8InternalAirySectorInterfaces (D t) Q.C₁ (E t).ρ := by
    have hfin := actual_internalAirySectorInterfaces_horizontal_finite (y:=y) (E t) Q (D t) (C t)
      (hZ t) (hRadius t) (hCut t) (hSeed t)
    rw [ae_iff]
    simp only [not_not]
    exact hfin.measure_zero (volume : Measure ℝ)
  filter_upwards [hN,hB false,hB true] with x hx h₀ h₁
  refine ⟨hx,?_⟩
  intro t
  cases t
  · exact h₀
  · exact h₁

/-- At each good abscissa the genuine stopped-row Cauchy integrand
has its ordinary moving-height limit. At bad abscissae no arbitrary
representative on a true contour or internal Airy boundary is used. -/
theorem actual_stopped_H_weighted_height_tendsto_ae
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (Bad : Set ℂ) {y : ℝ} {pole : ℂ} (hY : y≠pole.im) (j : Fin 2)
    (hAE : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), cartPoint x y∉Bad) :
    let H := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    (∀ z∉Bad, z.im=y → ContinuousAt (fun v => (H v).ofLp j) z) →
    ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
      Tendsto (fun t : ℝ => (H (cartPoint x t)).ofLp j/(cartPoint x t-pole))
        (𝓝 y) (𝓝 ((H (cartPoint x y)).ofLp j/(cartPoint x y-pole))) := by
  intro H hLoc
  filter_upwards [hAE] with x hx
  have hF : ContinuousAt (cartPoint x) y := by
    unfold cartPoint
    fun_prop
  have hDen : cartPoint x y-pole ≠ 0 := by
    intro h
    have he := congrArg Complex.im (sub_eq_zero.mp h)
    rw [cartPoint_im] at he
    exact hY he
  have hH0 := hLoc (cartPoint x y) hx (cartPoint_im _ _)
  have hH : ContinuousAt (fun t : ℝ => (H (cartPoint x t)).ofLp j) y :=
    hH0.tendsto.comp hF.tendsto
  exact (hH.div (hF.sub continuousAt_const) hDen).tendsto

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_and_internalAiry_horizontal_ae_clear
#print axioms Nuttall.DeficitI.actual_stopped_H_weighted_height_tendsto_ae

#print axioms Nuttall.DeficitI.actual_native_and_internalAiry_horizontal_bad_finite
