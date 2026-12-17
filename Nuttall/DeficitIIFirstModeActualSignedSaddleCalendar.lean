import Nuttall.DeficitIIFirstModeActualSignedNativeStationary
import Nuttall.DeficitIIFirstModeActualSignedNativeOldCutContacts
import Nuttall.DeficitIIFirstModeActualSignedNativeFixedCalendar
import Nuttall.DeficitIIFirstModeActualNativeAxisCalendarOfVelocity
import Nuttall.DeficitIIFirstModeSignedLowerInverseHorizontal

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
open LensActualEndpointSupport RightStripBoundary LensEndpointActualLift EndpointPositivity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000

/-- Produce one fixed and enlarged calendar for the actual signed
native contour. Both local axis comparisons, native contacts, and
stationary event sets are derived on the same pair of inverse charts. -/
theorem firstMode_actual_native_calendar_of_signed_saddle
    {e lam ru su rl sl dloU dhiU KU dloL dhiL KL : ℝ}
    (S : TempoA16Saddle e lam)
    {Q : Scales} {dlo dhi X ρ R₀ speed count : ℝ} {p : PhaseParameterVector}
    {circle : Bool → ℝ} (J : D10ActualNativeGeometry Q dlo dhi X ρ R₀ speed count p circle)
    (U : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b 1) (d66Chart S 1) ru su dloU dhiU KU)
    (L : PhysicalEndpointInverseCertificate
      (endpointPoint S.a S.b (-1)) (d66Chart S (-1)) rl sl dloL dhiL KL)
    (he : 0 ≤ e) (heSmall : e ≤ 1/100) (hbudget : 384*|S.a| ≤ e)
    (hTip : (J.contour.E true).chart.tip = endpointPoint S.a S.b 1)
    (hsu : 0 < su) (hsl : 0 < sl) (hrl : 0 < rl)
    (hU : (J.frame true).D.Z = U.Z) (hL : (J.frame false).D.Z = L.Z)
    (hρ : ρ ∈ Ioc 0 (d8OperatorRhoMax Q))
    (hBandρ : ρ ∈ Ioc 0 (min Q.ρmax (Q.my*(Q.S-Q.t₁)/(8*Q.V*(Q.C₁+1)))))
    (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi) (hLarge : 2*dhi≤Q.C₁)
    (hDepth : Q.V*Q.S≤p 1) (hb : 0 < p 1)
    (hMargin : ρ<Q.my*Q.S) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hCut : Q.C₁*ρ≤Q.S) (hCurv : Q.K*(2*ρ)<(1/2:ℝ)/Q.V)
    (hEnds : supportCut p X (-(p 1))=p 0 ∧ supportCut p X (p 1)=p 0)
    (hCont : ContinuousOn (supportCut p X) (Icc (-(p 1)) (p 1))) :
    let E := J.contour.E
    let D := fun tip => (J.frame tip).D
    let χ := LensEndpointActualLift.supportCut p X
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E J.N J.R)
    let C := d8AugmentedHeightParentCarrier E J.N J.R D Q.C₁ (p 1) χ
    let aux := fun j : Bool×Option Bool => d8InternalAiryUnitAxis (D j.1)
      (actualInternalAiryDirection (actualAuxAiryDirection j.2)) Q.C₁ (E j.1).ρ
    let stop := fun (tip bank : Bool) => if tip then J.stopU bank else J.stopL bank
    ∃ (exit : Bool → Option Bool → ℝ) (marks₀ : Finset ℝ),
    let H : Set ℝ := marks₀
    (0∈H ∧ -(p 1)∈H ∧ (p 1)∈H) ∧
    (∀ tip, ((E tip).outRay 0).im∈H) ∧
    (∀ tip, (E tip).chart.tip.im-(E tip).ρ∈H ∧ (E tip).chart.tip.im+(E tip).ρ∈H) ∧
    (∀ tip, let E₀ := E tip
      (if tip then E₀.chart.tip.im else E₀.chart.tip.im-E₀.ρ)∈H ∧
      (if tip then E₀.chart.tip.im+E₀.ρ else E₀.chart.tip.im)∈H) ∧
    (∀ j, ((A j).point 0).im∈H ∧
      ((A j).point (d8StoppedNativeHeightEndpoint E J.N J.R j)).im∈H) ∧
    (∀ j s, s∈(A j).support → ((A j).tangent s).im=0 → ((A j).point s).im∈H) ∧
    (∀ p q, p≠q → ∀ z∈C p∩C q, z.im∈H) ∧
    (∀ tip k,
      let u := actualInternalAiryDirection (actualAuxAiryDirection k)
      let P := fun t : ℝ => (D tip).Z (u*(t:ℂ))
      let g := fun t : ℝ => (P t).im
      let e := exit tip k
      e∈Ioo 0 (Q.C₁*(E tip).ρ) ∧
      d8InternalAiryUnitAxis (D tip) u Q.C₁ (E tip).ρ = P '' Icc 0 e ∧
      g 0∈H ∧ g e∈H ∧ (∀ t∈Icc 0 e, deriv g t = 0 → g t∈H)) ∧
    ∃ marks : Finset ℝ,
      H ⊆ (marks : Set ℝ) ∧
      actualEndpointProfileEndpointHeights E Q.C₁ ρ Q.c₁ stop ⊆ (marks : Set ℝ) ∧
      (∀ tip, d8ActualStoppedLensSeam E Q tip ∈ (marks : Set ℝ)) ∧
      (∀ i j z, z ∈ (A i).closedSource → (z ∈ curvedCut (p 1) χ ∨ z ∈ aux j) →
        z.im ∈ (marks : Set ℝ)) ∧
      (∀ j z, z ∈ curvedCut (p 1) χ → z ∈ aux j → z.im ∈ (marks : Set ℝ)) ∧
      (∀ j tip z, z ∈ aux j → z ∈ actualOriginalVerticalDiskPiece E tip →
        z.im ∈ (marks : Set ℝ)) := by
  intro E D χ A C aux stop
  have hS₀ : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hDU : (D true).Z₁ 0 = U.Z₁ 0 := by
    have hh := ((D true).first 0 (mem_closedBall_self hS₀.le)).1
    rw [hU] at hh
    exact hh.unique (((U.first 0 (mem_closedBall_self hsu.le))).1)
  have hDL : (D false).Z₁ 0 = L.Z₁ 0 := by
    have hh := ((D false).first 0 (mem_closedBall_self hS₀.le)).1
    rw [hL] at hh
    exact hh.unique (((L.first 0 (mem_closedBall_self hsl.le))).1)
  have hVel (tip : Bool) : (1/2:ℝ)*‖(D tip).Z₁ 0‖≤(-(D tip).Z₁ 0).re := by
    cases tip
    · rw [hDL]
      have hh := firstMode_signed_lower_inverse_center_horizontal S he heSmall hbudget U L hsu hsl hrl
      linarith only [hh]
    · rw [hDU]
      have hh := firstMode_signed_upper_inverse_center_horizontal S he heSmall hbudget U
      linarith only [hh]
  obtain ⟨hAxis,hVertical⟩ := firstMode_actual_native_axis_calendar_of_velocity
    J (d8OperatorRhoMax_allClearances Q hρ).1 hMargin hR hS hdhi hLarge hCut hb
    (by norm_num : (0:ℝ)<1/2) hCurv hEnds hCont hVel
  obtain ⟨hSeed,marks,hFin,hStat⟩ := firstMode_actual_native_stationary_of_signed_saddle
    S J U L he heSmall hbudget hTip hsu hsl hrl hU hL hρ.1 hSmall hdlo hdhi
  have hOld := firstMode_actual_native_old_cut_contacts J hBandρ hMargin hdhi hLarge hSmall
  exact firstMode_actual_native_fixed_and_enlarged_calendar
    J hρ hdhi hSmall hLarge hDepth hSeed hAxis hVertical hOld marks hFin hStat

end
end Nuttall.DeficitII
