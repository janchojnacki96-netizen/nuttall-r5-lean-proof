import Nuttall.DeficitIActualRetainedInternalAxisCalendar
import Nuttall.DeficitIActualStoppedNativeUnifiedHeightEvents
import Nuttall.DeficitIActualAugmentedOrderedHeightBand

/-! One physical event set for all square heights. The actual native
pieces, old cut, old short verticals, and the six retained auxiliary
Airy axes are chosen before the moving outer frame. -/
namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot LensCommonCollar
noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem exists_actual_fixed_augmented_physical_event_marks
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L F F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi σ : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      Q.R Q.S (dlo tip) (dhi tip) Q.K)
    (DC : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (σ tip))
    {b : ℝ} (χ : ℝ → ℝ)
    (hOut : ∀ tip : Bool, (E tip).o=if tip then I else -I)
    (hTip : ∀ tip : Bool, (E tip).chart.tip.im=if tip then b else -b)
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z) (hR : ∀ tip, (E tip).chart.R=Q.S)
    (hdhi : ∀ tip, 0<dhi tip) (hLarge : ∀ tip, 2*dhi tip≤Q.C₁)
    (hCut : ∀ tip, Q.C₁*(E tip).ρ<Q.S)
    (hSeed : ∀ (tip k : Bool), ∃ t : ℝ,
      t∈Ioo (-(E tip).chart.R) (E tip).chart.R ∧ ((E tip).chart.velocity k t).im≠0)
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hBank : ∀ bank tip z, z∈(d8StoppedCollarCarrier E false bank ∪
      d8StoppedCollarCarrier E true bank) ∪ (⋃ j, (M bank j).closedSource) →
      (E tip).ρ ≤ ‖z-(E tip).chart.tip‖)
    (hAxis : ∀ tip : Bool, curvedCut b χ ∩ ball (E tip).chart.tip (E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) Q.C₁ (E tip).ρ ∩ ball (E tip).chart.tip (E tip).ρ)
    (hVclear : ∀ tip : Bool, ∀ t∈Ioc 0 (E tip).ρ,
      (E tip).chart.tip+(E tip).o*(t:ℂ)∉d8InternalAirySectorInterfaces (D tip) Q.C₁ (E tip).ρ) :
    let J := D8StoppedArcIndex E M R
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let Iair := fun tip => d8InternalAirySectorInterfaces (D tip) Q.C₁ (E tip).ρ
    let C := d8AugmentedHeightParentCarrier E M R D Q.C₁ b χ
    (∀ i, ((A i).closedSource ∩ curvedCut b χ).Finite) →
    (∀ i, ((A i).closedSource ∩ (Iair false ∪ Iair true)).Finite) →
    ∀ N : Set ℂ, N.Finite →
    (∀ i j : J, i≠j → (A i).closedSource∩(A j).closedSource ⊆ N) →
    ∀ S : J→Set ℝ, (∀ j, (S j).Finite) →
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → ((A j).point s).im∈S j) →
    ∃ (exit : Bool → Option Bool → ℝ) (marks₀ : Finset ℝ),
    let H : Set ℝ := marks₀
    (0∈H ∧ -b∈H ∧ b∈H) ∧
    (∀ tip, ((E tip).outRay 0).im∈H) ∧
    (∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H) ∧
    (∀ tip, let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈H ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈H) ∧
    (∀ j, ((A j).point 0).im∈H ∧
      ((A j).point (d8StoppedNativeHeightEndpoint E M R j)).im∈H) ∧
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → ((A j).point s).im∈H) ∧
    (∀ p q, p≠q → ∀ z∈C p∩C q, z.im∈H) ∧
    (∀ tip k,
      let u := actualInternalAiryDirection (actualAuxAiryDirection k)
      let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip k
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈H ∧ g e∈H ∧ (∀ t∈Icc 0 e, deriv g t=0→g t∈H)) := by
  intro J A Iair C hNativeK hNativeI N hN hNN S hS hStat
  classical
  obtain ⟨exit,Haux,hAuxFin,_,hAux⟩ := exists_actual_retained_internal_axis_calendar E Q D DC
    hZ hR hdhi hLarge hCut hSeed
  obtain ⟨Hcross,hCrossFin,hTipOut,hNC,hKC,hAA,hAV,hVV⟩ :=
    actual_augmented_physical_cross_family_events E M R (a := (E false).chart.tip.re) D
      (fun tip => mul_nonneg Q.C₁_nonneg (E tip).ρ_pos.le) (fun tip => (hCut tip).le)
      hFrames hTip hOut hBank hAxis hVclear hNativeK hNativeI
  let B₀ : Set ℝ := ({0,-b,b} : Set ℝ) ∪
    range (fun tip : Bool => (E tip).chart.tip.im-(E tip).ρ) ∪
    range (fun tip : Bool => (E tip).chart.tip.im+(E tip).ρ)
  let B₁ := (Haux ∪ Hcross) ∪ (Complex.im '' N)
  let B₂ := (range (fun j : J => ((A j).point 0).im) ∪
    range (fun j : J => ((A j).point (d8StoppedNativeHeightEndpoint E M R j)).im)) ∪ ⋃ j, S j
  let H := (B₀ ∪ B₁) ∪ B₂
  have hB₀ : B₀.Finite := ((((finite_singleton b).insert (-b)).insert 0).union
    (finite_range _)).union (finite_range _)
  have hB₁ : B₁.Finite := (hAuxFin.union hCrossFin).union (hN.image _)
  have hB₂ : B₂.Finite := ((finite_range _).union (finite_range _)).union (finite_iUnion hS)
  have hH : H.Finite := (hB₀.union hB₁).union hB₂
  let marks₀ : Finset ℝ := hH.toFinset
  have hIH : H ⊆ (marks₀ : Set ℝ) := fun _ hz => hH.mem_toFinset.mpr hz
  have hBase : B₀⊆(marks₀ : Set ℝ) := fun _ hz => hIH (Or.inl (Or.inl hz))
  have hAux' : Haux⊆(marks₀ : Set ℝ) := fun _ hz => hIH (Or.inl (Or.inr (Or.inl (Or.inl hz))))
  have hCross : Hcross⊆(marks₀ : Set ℝ) := fun _ hz => hIH (Or.inl (Or.inr (Or.inl (Or.inr hz))))
  have hNI : Complex.im '' N⊆(marks₀ : Set ℝ) := fun _ hz => hIH (Or.inl (Or.inr (Or.inr hz)))
  have hB : B₂⊆(marks₀ : Set ℝ) := fun _ hz => hIH (Or.inr hz)
  have hExt (tip : Bool) : (E tip).chart.tip.im-(E tip).ρ∈(marks₀ : Set ℝ) ∧
      (E tip).chart.tip.im+(E tip).ρ∈(marks₀ : Set ℝ) :=
    ⟨hBase (Or.inl (Or.inr ⟨tip,rfl⟩)),hBase (Or.inr ⟨tip,rfl⟩)⟩
  have hCont := actual_augmented_parent_contact_height_of_physical_events E M R D Q.C₁ b χ
    (marks₀ : Set ℝ)
    (fun i j hij z hz => hNI ⟨z,hNN i j hij hz,rfl⟩)
    (fun i z hi hz => hCross (hNC i z hi hz))
    (fun z hk hz => hCross (hKC z hk hz))
    (fun k l z hk hx hy => hCross (hAA k l z hk hx hy))
    (fun k t z hx hy => hCross (hAV k t z hx hy))
    (fun t s z ht hx hy => hCross (hVV t s z ht hx hy))
  refine ⟨exit,marks₀,⟨?_,?_,?_⟩,fun tip => hCross (hTipOut tip).2,hExt,?_,?_,?_,hCont,?_⟩
  · exact hBase (Or.inl (Or.inl (by simp)))
  · exact hBase (Or.inl (Or.inl (by simp)))
  · exact hBase (Or.inl (Or.inl (by simp)))
  · intro tip E₀
    cases tip
    · exact ⟨(hExt false).1,hCross (hTipOut false).1⟩
    · exact ⟨hCross (hTipOut true).1,(hExt true).2⟩
  · intro j
    exact ⟨hB (Or.inl (Or.inl ⟨j,rfl⟩)),hB (Or.inl (Or.inr ⟨j,rfl⟩))⟩
  · intro j s hs hz
    exact hB (Or.inr (mem_iUnion_of_mem j (hStat j s hs hz)))
  · intro tip k u P g e
    obtain ⟨he,hImg,hFirst,hLast,hCrit⟩ := hAux tip k
    exact ⟨he,hImg,hAux' hFirst,hAux' hLast,fun t ht hz => hAux' (hCrit t ht hz)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actual_fixed_augmented_physical_event_marks
