import Nuttall.DeficitICauchyActualStoppedIndexedInternalContacts
import Nuttall.DeficitICauchyActualStoppedLipDiskExterior

/-! Supply the radius hypothesis for the canonical indexed physical
contact theorem from the exact two old native collar exits and the
already verified true stopped-lip model. No redefinition of a bank. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open LensCommonCollar LensEndpointAngles LensEndpointActualExit LensActualEndpointSupport
open LensHorizontalOverlap LensPhysicalOrientation

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem d8ActualNativeBank_radius_lower
    {q : Scales} {ι : Type*}
    (E : Bool → CauchyLensEndpointAssemblyData) (M : Bool → ι → CauchyAnalyticSource)
    {F F₁ F₂ : Bool → ℂ→ℂ} {dlo dhi ρ b yL yU : ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (F tip) q.R q.S dlo dhi q.K)
    (C : ∀ tip, Chart q (E tip).chart.tip (fun z => F tip (z-(E tip).chart.tip))
        (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (if tip then 1 else -1))
    (hZ : ∀ tip, (E tip).chart.Z=(D tip).Z)
    (hρE : ∀ tip, (E tip).ρ=ρ)
    (hA : (E true).chart.tip.im=b) (hB : (E false).chart.tip.im= -b)
    (hDepth : q.V*q.S≤b) (hρB : ρ<b) (hρ₁ : ρ<q.my*q.t₀)
    (hMid : Icc yL yU ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀))
    (hdhi : 0<dhi) (hSmall : 2*q.c₁≤q.C₁) (hC : 2*dhi≤q.C₁)
    (hStop : ∀ tip j, ((E tip).collar j).stop=q.C₁*ρ)
    (G : Bool→ℝ→ℝ) (last : Bool→Bool→ℝ)
    (hEnd : ∀ tip bank, last tip bank≤q.S)
    (hEndCut : ∀ tip bank, 2*(q.C₁*ρ)≤last tip bank)
    (hCarrier : ∀ bank,
      let c₀ := fun tip => ((E tip).collar (endpointLensUpper tip bank)).start
      let M₀ := fun tip => (D tip).Z '' modelSupport ρ q.c₁ q.C₁
        (c₀ tip) (last tip bank) (endpointLensUpper tip bank)
      d8StoppedNativeBankCarrier E M bank=(M₀ false ∪ M₀ true) ∪ graphPoint (G bank) '' Icc yL yU) :
    ∀ bank tip z, z∈d8StoppedNativeBankCarrier E M bank →
      (E tip).ρ≤‖z-(E tip).chart.tip‖ := by
  intro bank tip z hz
  let j := fun tip => endpointLensUpper tip bank
  let c₀ := fun tip => ((E tip).collar (j tip)).start
  let M₀ := fun tip => (D tip).Z '' modelSupport ρ q.c₁ q.C₁
    (c₀ tip) (last tip bank) (j tip)
  have hEndHit (tip : Bool) :
      ‖(D tip).Z (lensRay (j tip) (c₀ tip))-(E tip).chart.tip‖=(E tip).ρ := by
    have H := ((E tip).collar (j tip)).circle_exit
    rw [(E tip).side (j tip)] at H
    change ‖(E tip).chart.Z (cauchyAiryLensDirection (j tip)*(c₀ tip:ℂ))-(E tip).chart.tip‖=(E tip).ρ at H
    rw [hZ tip,airyDirection_mul_eq_lensRay] at H
    exact H
  have hStart (tip : Bool) : 0<c₀ tip := ((E tip).collar (j tip)).start_pos
  have hStartStop (tip : Bool) : c₀ tip≤q.C₁*ρ := by
    have H := ((E tip).collar (j tip)).regular.ordered
    rw [hStop tip (j tip)] at H
    exact H
  have hSep : 2*b≤‖(E true).chart.tip-(E false).chart.tip‖ := by
    have H := Complex.im_le_norm ((E true).chart.tip-(E false).chart.tip)
    rw [Complex.sub_im,hA,hB] at H
    linarith only [H]
  have hM : z∈(M₀ false ∪ M₀ true) ∪ graphPoint (G bank) '' Icc yL yU := by
    have H := hCarrier bank
    change d8StoppedNativeBankCarrier E M bank=(M₀ false ∪ M₀ true) ∪ graphPoint (G bank) '' Icc yL yU at H
    rwa [← H]
  cases tip
  · have hSep' : 2*b≤‖(E false).chart.tip-(E true).chart.tip‖ := by
      rw [norm_sub_rev]
      exact hSep
    have hp : z∈((((D false).Z '' modelSupport (E false).ρ q.c₁ q.C₁
      (c₀ false) (last false bank) (j false)) ∪
      ((D true).Z '' modelSupport (E false).ρ q.c₁ q.C₁
      (c₀ true) (last true bank) (j true))) ∪ graphPoint (G bank) '' Icc yL yU) := by
      simpa only [hρE false] using hM
    exact d8ActualStoppedLip_radius_lower (E false) (D false) (C true) (j false) (j true)
      hSep' hDepth (Or.inr hB) hMid (by simpa only [hρE false] using hρ₁)
      (by simpa only [hρE false] using hρB) hdhi hSmall hC
      (hStart false) (by simpa only [hρE false] using hStartStop false)
      (hEnd false bank) (by simpa only [hρE false] using hEndCut false bank)
      (hStart true) (by simpa only [hρE false] using hStartStop true)
      (hEnd true bank) (by simpa only [hρE false] using hEndCut true bank) (hEndHit false) hp
  · have hp : z∈((((D true).Z '' modelSupport (E true).ρ q.c₁ q.C₁
      (c₀ true) (last true bank) (j true)) ∪
      ((D false).Z '' modelSupport (E true).ρ q.c₁ q.C₁
      (c₀ false) (last false bank) (j false))) ∪ graphPoint (G bank) '' Icc yL yU) := by
      rw [Set.union_comm ((D true).Z '' modelSupport (E true).ρ q.c₁ q.C₁
        (c₀ true) (last true bank) (j true)) ((D false).Z '' modelSupport (E true).ρ q.c₁ q.C₁
        (c₀ false) (last false bank) (j false))]
      simpa only [hρE true] using hM
    exact d8ActualStoppedLip_radius_lower (E true) (D true) (C false) (j true) (j false)
      hSep hDepth (Or.inl hA) hMid (by simpa only [hρE true] using hρ₁)
      (by simpa only [hρE true] using hρB) hdhi hSmall hC
      (hStart true) (by simpa only [hρE true] using hStartStop true)
      (hEnd true bank) (by simpa only [hρE true] using hEndCut true bank)
      (hStart false) (by simpa only [hρE true] using hStartStop false)
      (hEnd false bank) (by simpa only [hρE true] using hEndCut false bank) (hEndHit true) hp

end
end Nuttall.DeficitI
