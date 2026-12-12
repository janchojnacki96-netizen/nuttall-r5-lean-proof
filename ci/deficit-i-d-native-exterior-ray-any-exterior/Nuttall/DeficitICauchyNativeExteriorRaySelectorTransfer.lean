import Nuttall.DeficitICauchyNativeExteriorRayEscape
import Nuttall.DeficitICauchyNativeExteriorRaySequenceCongr

/-! The exact native ray traces of the calibrated exterior row transfer
to a supplied physical H once its literal exterior selector has been
proved. Agreement is required only off the actual native contour;
values assigned to the contour itself are immaterial. -/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Nuttall.DeficitI

set_option maxHeartbeats 1200000 in
/-- Existing native normal escape and congruence, without fixing
the exterior gauge. The upper-level emitter uses exactly this
transfer with its own upper-level exterior function and both
already synchronized bank traces. -/
theorem d8NativeExteriorRay_sameSequence_of_exteriorBranch
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {a b ρ : ℝ}
    (hb : 0 ≤ b)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (hRadius : ∀ i, (E i).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource))
    (hOpp : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hRays : ∀ tip b i,
      Disjoint ((E tip).analyticSource (.inr none)).closedSource (M b i).closedSource)
    {K G : Set ℂ} (hK : IsClosed K) (hKheight : ∀ z ∈ K, |z.im| ≤ b)
    (hG : G ⊆ d8NativeFiniteLensBarrier E Lip K)
    (H Hext : ℂ → D8Row) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (r : Bool → Bool → ℝ → D8Row) (Δ : Bool → ℝ → D8JumpMatrix) :
    let N := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Sasm := ⋃ l, (N l).closedSource
    let ir := d8NativeExteriorRayIndex E M R
    let A := fun i => N (ir i)
    let e := fun i => d8StoppedContourOrientation circle kind (ir i).1
    (∀ i j, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ᶠ v in 𝓝[>] (0:ℝ),
        (A i).point s+((((e i*physicalMellinBankSign j)*v:ℝ):ℂ)*I)*(A i).tangent s ∉ Sasm) →
    (∀ z ∉ Sasm, z ∉ G → ¬ Bornology.IsBounded (connectedComponentIn Gᶜ z) → H z = Hext z) →
    D8ExteriorNativeSequence A e Hext κ r Δ →
    D8ExteriorNativeSequence A e H κ r Δ := by
  intro N Sasm ir A e hMiss hSelector hSeq
  apply hSeq.congr_eventually_normal hκ
  intro i j
  have hSupport : (A i).support = Ioi (0:ℝ) := rfl
  filter_upwards [ae_restrict_mem (μ:=volume) (A i).support_measurable,hMiss i j] with s hs hms
  have hs₀ : 0 < s := Set.mem_Ioi.mp (hSupport ▸ hs)
  have hEsc := d8NativeExteriorRay_eventually_unbounded_component E M R circle kind hb
    hTip hOut hRadius Lip hLip hOpp hRays hK hKheight hG i j hs₀
  exact (hms.and hEsc).mono fun _ hv =>
    (hSelector _ hv.1 hv.2.1 hv.2.2).symm

set_option maxHeartbeats 1200000 in
/-- The original calibrated exterior branch is the same exact transfer. -/
theorem d8NativeExteriorRay_sameSequence_of_literalExteriorBranch
    {ι : Type*} [Fintype ι] (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → ι → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    {q p : ℕ} {a b ρ u h R₀ lam d ε : ℝ} {χ : ℝ → ℝ} (c : Fin p → ℂ)
    (hb : 0 ≤ b)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I)
    (hRadius : ∀ i, (E i).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ b, Lip b = ((d8StoppedCollarCarrier E false b ∪ d8StoppedCollarCarrier E true b) ∪
      ⋃ i, (M b i).closedSource))
    (hOpp : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hRays : ∀ tip b i,
      Disjoint ((E tip).analyticSource (.inr none)).closedSource (M b i).closedSource)
    {K G : Set ℂ} (hK : IsClosed K) (hKheight : ∀ z ∈ K, |z.im| ≤ b)
    (hG : G ⊆ d8NativeFiniteLensBarrier E Lip K)
    (H : ℂ → D8Row) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (r : Bool → Bool → ℝ → D8Row) (Δ : Bool → ℝ → D8JumpMatrix) :
    let N := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Sasm := ⋃ l, (N l).closedSource
    let ir := d8NativeExteriorRayIndex E M R
    let A := fun i => N (ir i)
    let e := fun i => d8StoppedContourOrientation circle kind (ir i).1
    let Hext := fun z => d8ExteriorPairRow (physicalMellinExteriorRow q p a b u h R₀ lam d ε χ c
      (calibratedMellinLevel a u h R₀ lam ε) z)
    (∀ i j, ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ᶠ v in 𝓝[>] (0:ℝ),
        (A i).point s+((((e i*physicalMellinBankSign j)*v:ℝ):ℂ)*I)*(A i).tangent s ∉ Sasm) →
    (∀ z ∉ Sasm, z ∉ G → ¬ Bornology.IsBounded (connectedComponentIn Gᶜ z) → H z = Hext z) →
    D8ExteriorNativeSequence A e Hext κ r Δ →
    D8ExteriorNativeSequence A e H κ r Δ := by
  intro N Sasm ir A e Hext hMiss hSelector hSeq
  exact d8NativeExteriorRay_sameSequence_of_exteriorBranch E M R circle kind
    hb hTip hOut hRadius Lip hLip hOpp hRays hK hKheight hG
    H Hext κ hκ r Δ hMiss hSelector hSeq

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8NativeExteriorRay_sameSequence_of_exteriorBranch
#print axioms Nuttall.DeficitI.d8NativeExteriorRay_sameSequence_of_literalExteriorBranch
