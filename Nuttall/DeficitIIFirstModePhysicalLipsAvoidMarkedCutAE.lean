import Nuttall.DeficitIIFirstModeLensForcing
import Nuttall.DeficitIIFirstModeActualSignedNativeHeightFibres

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LensEndpointActualLift RightStripBoundary EndpointPositivity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000 in
/-- Discard the finite preimage of the *same* marked heights on
the actual finite lip carrier. The real line and old-cut contacts
are treated together, without strengthening their separation. -/
theorem firstMode_actual_native_lips_ae_avoid_old_cut_and_real
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {par : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count par circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    (marks : Finset ℝ) (h0 : (0:ℝ) ∈ marks) :
    let G := J.contour
    let A := d10StoppedSource G.E G.N G.R
    let K := curvedCut (par 1) (supportCut par X)
    (∀ i z, z ∈ (A i).closedSource → z ∈ K → z.im ∈ marks) →
    ∀ i, ∀ᵐ s ∂(volume : Measure ℝ).restrict (c59LipSupport G i),
      (A i).point s ∉ K ∧ ((A i).point s).im ≠ 0 := by
  intro G A K hOld i
  have hSub : c59LipSupport G i ⊆ (A i).support := by
    rcases i with ⟨p,j⟩
    rcases p with ⟨t,c⟩|⟨b,k⟩
    · rcases c with c|o
      · exact empty_subset _
      · cases o with
        | none => exact empty_subset _
        | some s => exact Subset.rfl
    · exact Subset.rfl
  let bad := (A i).support ∩ (fun s => ((A i).point s).im) ⁻¹' (marks : Set ℝ)
  have hFinite : bad.Finite :=
    firstMode_actual_native_finite_height_of_signed_saddle S J U L he heSmall hbudget hTip
      hsu hsl hrl hU hL hρ hSmall hdlo hdhi marks.finite_toSet i
  have hZero : (volume : Measure ℝ) bad = 0 := by
    first | exact hFinite.measure_zero _ | exact hFinite.countable.measure_zero _
  have hAway₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ∉ bad := by
    rw [ae_iff]
    have heq : {a : ℝ | a ∈ bad} = bad := Set.ext (fun _ => Iff.rfl)
    simpa only [not_not,heq] using hZero
  have hMeas := (c59_lip_support_receipt G i).1
  have hAway : ∀ᵐ s ∂(volume : Measure ℝ).restrict (c59LipSupport G i), s ∉ bad :=
    (ae_restrict_iff' hMeas).mpr (hAway₀.mono fun _ h _ => h)
  filter_upwards [ae_restrict_mem hMeas,hAway] with s hs hNot
  have hs₀ := hSub hs
  have hP : (A i).point s ∈ (A i).closedSource := subset_closure ⟨s,hs₀,rfl⟩
  have hReg : ((A i).point s).im ∉ marks := fun hm => hNot ⟨hs₀,hm⟩
  exact ⟨fun hK => hReg (hOld i _ hP hK),fun he => hReg (he.symm ▸ h0)⟩

end
end Nuttall.DeficitII
