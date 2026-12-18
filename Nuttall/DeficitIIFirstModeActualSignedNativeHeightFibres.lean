import Nuttall.DeficitIIFirstModeFiniteHeightOfCertifiedAtlas
import Nuttall.DeficitID10ActualNativeHeightFibreGeometry

namespace Nuttall.DeficitII
open Complex Set Nuttall.DeficitI LensCommonCollar EndpointPositivity TruncatedDeformation
open RightStripBoundary LensEndpointActualLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- All fibres of the actual native arclength parameter over a finite
set of heights are finite in the signed saddle regime. The signed
chart seeds and the literal native turns use the same realized stop.
No hypothesis that the saddle abscissa is nonnegative is used. -/
theorem firstMode_actual_native_finite_height_of_signed_saddle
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
    (hρ : 0 < ρ) (hSmall : 2*Q.c₁ ≤ Q.C₁) (hdlo : 0<dlo) (hdhi : 0<dhi)
    {levels : Set ℝ} (hLevels : levels.Finite) :
    let E := J.contour.E
    let A := d10StoppedSource E J.contour.N J.contour.R
    ∀ j, ((A j).support ∩ (fun t => ((A j).point t).im) ⁻¹' levels).Finite := by
  intro E A
  have hER (tip : Bool) : 0 < (E tip).chart.R := by
    change 0 < (J.frame tip).E.chart.R
    rw [(J.frame tip).modelRadius]
    exact Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hStop (tip k : Bool) : ((E tip).collar k).stop < (E tip).chart.R := by
    change ((J.frame tip).E.collar k).stop < (J.frame tip).E.chart.R
    rw [(J.frame tip).collarStop k,(J.frame tip).modelRadius]
    have hTop : Q.upper<Q.S := by unfold Scales.upper; linarith only [Q.t₁_lt_S]
    have hCap := (J.stopLower false).1.trans_lt ((J.stops false).1.2.trans hTop)
    have hn : 0≤Q.C₁*ρ := mul_nonneg Q.C₁_nonneg hρ.le
    linarith only [hCap,hn]
  exact firstMode_stopped_native_finite_height_of_certified_atlas
    S E J.N J.R U L he heSmall hbudget hER hTip hsu hsl hrl
    ((J.frame true).Z_eq.trans hU) ((J.frame false).Z_eq.trans hL)
    J.contour.hOut hStop hLevels
    (J.turn_native_finite_height_pullbacks hρ hSmall hdlo hdhi hLevels)
    (J.parallel_parent_height_graph hρ hSmall) J.middle_parent_height_graph

end
end Nuttall.DeficitII
